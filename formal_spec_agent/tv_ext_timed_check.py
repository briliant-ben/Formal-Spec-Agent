"""Generic M3c Translation Validation checker for timed extended EFSMs
(bytes variables, typed event fields, emit buffers, commit-before-emit,
guard memoization, timers, `strcmp` tie-breaking, and `fsa_rt_*_cert` sites).

Invoked by `tv_check.py` for modules where `is_ext_timed_subset` is true.
Zero protocol-specific names or rule answers are hardcoded here.
"""
from __future__ import annotations

import concurrent.futures
import json
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any

from . import lean_timed_contracts
from .lean_timed_check import MODULES as BASE_LEAN_MODULES
from .tv_c_frontend import (
    TCB_AND_ASSUMPTIONS,
    parse_c_module,
    parse_runtime_subset_defs,
)
from .tv_ext_check import (
    EXT_RUNTIME_CONTRACTS,
    _ExtLowerer,
    _action_cap_risk_ops,
    _extract_approved_expr_names,
    _lbytes,
    _lint,
    _llist_int,
    _llist_nat,
    _lmat_int,
    _lmat_nat,
    _macro_int,
)


TIMED_RUNTIME_CONTRACTS = list(EXT_RUNTIME_CONTRACTS) + [
    {'symbol': 'fsa_rt_add', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaAdd', 'note': 'Checked int64 addition; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_sub', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaSub', 'note': 'Checked int64 subtraction; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_mul', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaMul', 'note': 'Checked int64 multiplication; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_add_cert', 'status': 'lean_proved_callsite', 'lean_model': 'TVRuntime.fsaAddCertFast', 'note': 'Fast-mode unchecked add; every call site discharged overflow-free in Lean.'},
    {'symbol': 'fsa_rt_sub_cert', 'status': 'lean_proved_callsite', 'lean_model': 'TVRuntime.fsaSubCertFast', 'note': 'Fast-mode unchecked sub; every call site discharged overflow-free in Lean.'},
    {'symbol': 'fsa_rt_mul_cert', 'status': 'lean_proved_callsite', 'lean_model': 'TVRuntime.fsaMulCertFast', 'note': 'Fast-mode unchecked mul; every call site discharged overflow-free in Lean.'},
    {'symbol': 'fsa_min', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaMin', 'note': 'Pure int64 min helper.'},
    {'symbol': 'fsa_rt_at', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaAtOrZero', 'note': 'Bounds-checked byte read with 0 default.'},
    {'symbol': 'fsa_rt_u16be', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaReadU16be', 'note': 'Big-endian u16 read helper.'},
    {'symbol': 'fsa_rt_u32be', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaReadU32be', 'note': 'Big-endian u32 read helper.'},
    {'symbol': 'fsa_rt_bvar_append', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaAppendBvar', 'note': 'Bounded byte-variable append/truncate helper.'},
    {'symbol': 'fsa_zero_svars', 'status': 'contract_dependent', 'lean_model': 'CExtStmt.zeroSVars', 'note': 'Bulk scalar slot zeroing helper.'},
    {'symbol': 'fsa_seq_add', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaSeqAdd', 'note': 'Mod-2^32 sequence addition.'},
    {'symbol': 'fsa_seq_dist', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaSeqDist', 'note': 'Mod-2^32 sequence distance.'},
    {'symbol': 'fsa_seq_lt', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaSeqLt', 'note': 'RFC 1982 strict sequence ordering.'},
    {'symbol': 'fsa_seq_le', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaSeqLe', 'note': 'RFC 1982 sequence ordering.'},
    {'symbol': 'fsa_seq_comparable', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaSeqComparable', 'note': 'RFC 1982 sequence comparability.'},
    {'symbol': 'strcmp', 'status': 'contract_dependent', 'lean_model': 'String.lt', 'note': 'POSIX C lexicographic string comparison on static ASCII timer_names.'},
]


def _lbytes_fast(bs: list[int]) -> str:
    if not bs:
        return '([] : Bytes)'
    inner = ', '.join(f'Fin.ofNat 256 {b}' for b in bs)
    return f'([{inner}] : Bytes)'


_lbytes = _lbytes_fast  # shadow imported _lbytes to avoid `by decide` metavariables in litBytes


def _lstr(s: str) -> str:
    return json.dumps(s)


def _llist_str(xs: list[str]) -> str:
    return '[' + ', '.join(_lstr(x) for x in xs) + ']'


class _TimedExtLowerer(_ExtLowerer):
    """Extends `_ExtLowerer` with M3c/M3d/M3ef ops, casts, templates, `if_append_bvar`,
    `zero_svars`, `assign_block`, `arm_timer`, `cancel_timer`, and `lead_skip` for `etmpl`."""

    def _const_nat(self, e: dict[str, Any], default: int = 0) -> int:
        if e.get('kind') == 'int':
            return int(e['value'])
        raise ValueError(f'Expected constant shift count, got {e}')

    def _lower_helper_with_locals(self, cal: str, args: list[dict[str, Any]], env: dict[str, tuple[str, str]], want_bytes: bool) -> str:
        h = self.helpers[cal]
        sub_env = dict(env)
        for pname, aexpr in zip(h['params'], args):
            if pname in ('m', 'ev', 'rt'):
                continue
            if self._is_bytes_expr(aexpr, env):
                sub_env[pname] = ('b', self.lower_b(aexpr, env))
            else:
                sub_env[pname] = ('i', self.lower_i(aexpr, env))
        for loc in h.get('locals') or []:
            is_b = 'fsa_slice_t' in loc.get('c_type', '') or self._is_bytes_expr(loc['expr'], sub_env)
            sub_env[loc['name']] = ('b', self.lower_b(loc['expr'], sub_env)) if is_b else ('i', self.lower_i(loc['expr'], sub_env))
        body_l = self.lower_b(h['expr'], sub_env) if want_bytes else self.lower_i(h['expr'], sub_env)
        if not want_bytes and h.get('memo_slot') is not None:
            return f'CExtIExpr.memoI {h["memo_slot"]} ({body_l})'
        return body_l

    def lower_i(self, e: dict[str, Any], env: dict[str, tuple[str, str]]) -> str:
        k = e['kind']
        if k == 'min':
            return f'CExtIExpr.minE ({self.lower_i(e["lhs"], env)}) ({self.lower_i(e["rhs"], env)})'
        if k == 'fsa_rt_at' or k == 'rt_at':
            return f'CExtIExpr.rtAt ({self.lower_b(e["arg"], env)}) ({self.lower_i(e["offset"], env)})'
        if k == 'fsa_rt_u16be' or k == 'rt_u16be':
            return f'CExtIExpr.rtU16be ({self.lower_b(e["arg"], env)}) ({self.lower_i(e["offset"], env)})'
        if k == 'fsa_rt_u32be' or k == 'rt_u32be':
            return f'CExtIExpr.rtU32be ({self.lower_b(e["arg"], env)}) ({self.lower_i(e["offset"], env)})'
        if k == 'trunc_u':
            return f'CExtIExpr.truncU {int(e["modulus"])} ({self.lower_i(e["arg"], env)})'
        if k == 'bit_and':
            ctor = 'bitAndU32' if int(e.get('width', 64)) == 32 else 'bitAndU64'
            return f'CExtIExpr.{ctor} ({self.lower_i(e["lhs"], env)}) ({self.lower_i(e["rhs"], env)})'
        if k == 'binop' and e['op'] in ('mul', 'bit_or', 'shl', 'shr'):
            op = e['op']
            if op == 'mul':
                return f'CExtIExpr.mulE ({self.lower_i(e["lhs"], env)}) ({self.lower_i(e["rhs"], env)})'
            if op == 'bit_or':
                return f'CExtIExpr.bitOr ({self.lower_i(e["lhs"], env)}) ({self.lower_i(e["rhs"], env)})'
            if op == 'shl':
                return f'CExtIExpr.shl ({self.lower_i(e["lhs"], env)}) {self._const_nat(e["rhs"])}'
            if op == 'shr':
                return f'CExtIExpr.shr ({self.lower_i(e["lhs"], env)}) {self._const_nat(e["rhs"])}'
        if k == 'rt_arith' and e['op'] == 'mul':
            ctor = 'rtMulCert' if bool(e.get('certified')) else 'rtMul'
            return f'CExtIExpr.{ctor} ({self.lower_i(e["lhs"], env)}) ({self.lower_i(e["rhs"], env)})'
        if k in ('fsa_seq_add', 'fsa_seq_dist', 'fsa_seq_lt', 'fsa_seq_le', 'fsa_seq_comparable'):
            cmap = {
                'fsa_seq_add': 'seqAdd', 'fsa_seq_dist': 'seqDist',
                'fsa_seq_lt': 'seqLt', 'fsa_seq_le': 'seqLe',
                'fsa_seq_comparable': 'seqComparable',
            }
            return f'CExtIExpr.{cmap[k]} ({self.lower_i(e["lhs"], env)}) ({self.lower_i(e["rhs"], env)})'
        if k == 'helper_call':
            return self._lower_helper_with_locals(e['callee'], e['args'], env, want_bytes=False)
        return super().lower_i(e, env)

    def lower_b(self, e: dict[str, Any], env: dict[str, tuple[str, str]]) -> str:
        if e['kind'] == 'helper_call':
            return self._lower_helper_with_locals(e['callee'], e['args'], env, want_bytes=True)
        if e['kind'] == 'lit_bytes':
            return f'CExtBExpr.litBytes {_lbytes_fast(self.byte_lits[e["name"]][:e["len"]])}'
        if e['kind'] in ('concatv', 'rt_concat'):
            return 'CExtBExpr.rtConcatv [' + ', '.join(self.lower_b(p, env) for p in e['parts']) + ']'
        return super().lower_b(e, env)

    def _emit_stmt_list(self, stmts: list[dict[str, Any]], env: dict[str, tuple[str, str]], out: list[str]) -> None:
        for st in stmts:
            sk = st['kind']
            if sk == 'assign_svar':
                out.append(f'CExtStmt.assignSVar {st["slot"]} ({self.lower_i(st["value"], env)})')
            elif sk == 'assign_bvar':
                out.append(f'CExtStmt.assignBVar {st["slot"]} ({self.lower_b(st["value"], env)})')
            elif sk == 'append_bvar':
                out.append(f'CExtStmt.appendBVar {st["slot"]} ({self.lower_b(st["value"], env)}) {int(st["max_len"])}')
            elif sk == 'if_append_bvar':
                out.append(f'CExtStmt.ifAppendBVar ({self.lower_i(st["cond"], env)}) {st["slot"]} ({self.lower_b(st["value"], env)}) {int(st["max_len"])}')
            elif sk == 'zero_svars':
                out.append(f'CExtStmt.zeroSVars {_llist_nat(st["slots"])}')
            elif sk == 'arm_timer':
                out.append(f'CExtStmt.armTimer {st["timer"]} ({self.lower_i(st["delay"], env)})')
            elif sk == 'cancel_timer':
                out.append(f'CExtStmt.cancelTimer {st["timer"]}')
            elif sk == 'assign_block':
                blk_env = dict(env)
                for loc in st['locals']:
                    is_b = 'fsa_slice_t' in loc['c_type'] or self._is_bytes_expr(loc['expr'], blk_env)
                    if is_b:
                        lid = self._fresh_bytes()
                        out.append(f'CExtStmt.letBytes {lid} ({self.lower_b(loc["expr"], blk_env)})')
                        blk_env[loc['name']] = ('b', f'CExtBExpr.locBytes {lid}')
                    else:
                        lid = self._fresh_int()
                        out.append(f'CExtStmt.letInt {lid} ({self.lower_i(loc["expr"], blk_env)})')
                        blk_env[loc['name']] = ('i', f'CExtIExpr.locInt {lid}')
                self._emit_stmt_list(st['stmts'], blk_env, out)
            elif sk == 'emit_block':
                blk_env = dict(env)
                for loc in st['locals']:
                    is_b = 'fsa_slice_t' in loc['c_type'] or self._is_bytes_expr(loc['expr'], blk_env)
                    if is_b:
                        lid = self._fresh_bytes()
                        out.append(f'CExtStmt.letBytes {lid} ({self.lower_b(loc["expr"], blk_env)})')
                        blk_env[loc['name']] = ('b', f'CExtBExpr.locBytes {lid}')
                    else:
                        lid = self._fresh_int()
                        out.append(f'CExtStmt.letInt {lid} ({self.lower_i(loc["expr"], blk_env)})')
                        blk_env[loc['name']] = ('i', f'CExtIExpr.locInt {lid}')
                call = st['call']
                if call['kind'] == 'call_push_msg':
                    out.append(self._lower_push_msg(call['callee'], call['args'], blk_env))
                elif call['kind'] == 'call_etmpl':
                    et = self.etmpls[call['callee']]
                    lead_skip = int(et.get('lead_skip', 3))
                    et_env: dict[str, tuple[str, str]] = {}
                    for p_idx, pn in enumerate(et['params'][lead_skip:]):
                        aexpr = call['args'][p_idx]
                        if self._is_bytes_expr(aexpr, blk_env):
                            et_env[pn] = ('b', self.lower_b(aexpr, blk_env))
                        else:
                            et_env[pn] = ('i', self.lower_i(aexpr, blk_env))
                    for loc in et['locals']:
                        is_b = 'fsa_slice_t' in loc['c_type'] or self._is_bytes_expr(loc['expr'], et_env)
                        if is_b:
                            lid = self._fresh_bytes()
                            out.append(f'CExtStmt.letBytes {lid} ({self.lower_b(loc["expr"], et_env)})')
                            et_env[loc['name']] = ('b', f'CExtBExpr.locBytes {lid}')
                        else:
                            lid = self._fresh_int()
                            out.append(f'CExtStmt.letInt {lid} ({self.lower_i(loc["expr"], et_env)})')
                            et_env[loc['name']] = ('i', f'CExtIExpr.locInt {lid}')
                    for em in et['emits']:
                        out.append(self._lower_push_msg(em['push_fn'], em['args'], et_env))
                else:
                    raise ValueError(f'Unsupported emit block call: {call}')
            else:
                raise ValueError(f'Unsupported timed ext action stmt: {st}')

    def lower_action(self, stmts: list[dict[str, Any]]) -> str:
        self.next_loc_int = 0
        self.next_loc_bytes = 0
        out: list[str] = []
        self._emit_stmt_list(stmts, {}, out)
        return '[' + ', '.join(out) + ']'


def _render_timed_c_module_def(tag: str, parsed: dict[str, Any], model: dict[str, Any] | None = None) -> str:
    pfx_u = parsed['module_prefix'].upper()
    m = parsed['build_config']['macros']
    sa = _macro_int(m, 'FSA_STRICT', 0) != 0
    cc = _macro_int(m, f'{pfx_u}_CHECK_CONFLICTS', 0) != 0
    rb = _macro_int(m, f'{pfx_u}_ATOMIC_ROLLBACK', 0) != 0
    ci = _macro_int(m, f'{pfx_u}_CHECK_INVARIANTS', 0) != 0
    tb = parsed['tables']
    pb = parsed['parsed_bodies']
    ti = pb['timer_info'] or {
        'num_timers': 0, 'timer_events': [], 'timer_names': [],
        'due_gt_strict': True, 'tie_break_lt': True, 'max_timer_steps': 0,
        'expiring_cancels_active': True,
    }
    low = _TimedExtLowerer(parsed)

    invs = [low.lower_i(inv, {}) for inv in (pb['check_inv_err'] or [])]
    guards = [low.lower_i(pb['eval_guard']['guards'][i], {}) for i in sorted(pb['eval_guard']['guards'])]
    actions = [low.lower_action(pb['run_action']['actions'][i]) for i in sorted(pb['run_action']['actions'])]
    bvar_caps = pb['bvar_caps']
    byte_cap = _macro_int(m, f'{pfx_u}_BYTE_CAP', 6600)
    ev_kinds = [row[:tb['event_nfields'][ei]] for ei, row in enumerate(tb.get('event_kinds', []))]

    # Compute C <-> IR timer permutation (C uses model JSON insertion order; IR uses sorted names).
    ir_timers = sorted((model or {}).get('timers', {}).keys())
    raw_c_names = list(ti.get('timer_names') or [])
    if ti['num_timers'] == 0:
        c_timers: list[str] = []
    elif ti['num_timers'] == 1:
        c_timers = list(ir_timers)
    else:
        c_timers = raw_c_names
    c_to_ir_timer = [ir_timers.index(nm) for nm in c_timers] if ir_timers else []

    return '\n'.join([
        f'def cfg_{tag} : CExtRuntimeCfg := {{',
        f'  strictArith := {"true" if sa else "false"},',
        f'  checkConflicts := {"true" if cc else "false"},',
        f'  atomicRollback := {"true" if rb else "false"},',
        f'  checkInvariants := {"true" if ci else "false"},',
        f'}}',
        f'def cModule_{tag} : CExtModule := {{',
        f'  numStates := {_macro_int(m, f"{pfx_u}_NUM_STATES", 0)},',
        f'  numSVars := {_macro_int(m, f"{pfx_u}_NUM_SCALAR_VARS", 0)},',
        f'  numBVars := {_macro_int(m, f"{pfx_u}_NUM_BYTE_VARS", 0)},',
        f'  numEvents := {_macro_int(m, f"{pfx_u}_NUM_EVENTS", 0)},',
        f'  numMessages := {_macro_int(m, f"{pfx_u}_NUM_MESSAGES", 0)},',
        f'  numRules := {_macro_int(m, f"{pfx_u}_NUM_RULES", 0)},',
        f'  byteCap := {byte_cap},',
        f'  bvarCaps := {_llist_nat(bvar_caps)},',
        f'  eventOrigin := {_llist_nat(tb.get("event_origin", []))},',
        f'  eventNfields := {_llist_nat(tb.get("event_nfields", []))},',
        f'  eventKinds := {_lmat_nat(ev_kinds)},',
        f'  commitBeforeEmit := {"true" if pb["run_action"]["commit_before_emit"] else "false"},',
        f'  invariants := [{", ".join(invs)}],',
        f'  guards := [{", ".join(guards)}],',
        f'  actions := [{", ".join(actions)}],',
        f'  ruleGidx := {_llist_nat(tb.get("rule_gidx", []))},',
        f'  ruleAidx := {_llist_nat(tb.get("rule_aidx", []))},',
        f'  ruleToState := {_llist_nat(tb.get("rule_to_state", []))},',
        f'  bktRules := {_llist_nat(tb.get("bkt_rules", []))},',
        f'  bktOff := {_llist_nat(tb.get("bkt_off", []))},',
        f'  bktLen := {_llist_nat(tb.get("bkt_len", []))},',
        f'  seBkt := {_lmat_int(tb.get("se_bkt", []))},',
        f'  numTimers := {ti["num_timers"]},',
        f'  timerEvents := {_llist_nat(ti["timer_events"])},',
        f'  timerNames := {_llist_str(ti["timer_names"])},',
        f'  cToIrTimer := {_llist_nat(c_to_ir_timer)},',
        f'  dueGtStrict := {"true" if ti["due_gt_strict"] else "false"},',
        f'  tieBreakLt := {"true" if ti["tie_break_lt"] else "false"},',
        f'  maxTimerSteps := {ti["max_timer_steps"]},',
        f'  expiringCancelsActive := {"true" if ti["expiring_cancels_active"] else "false"},',
        f'}}',
        '',
    ])


def _has_nested_cert(x: Any) -> bool:
    if isinstance(x, dict):
        if x.get('kind') == 'rt_arith' and x.get('certified'):
            return True
        return any(_has_nested_cert(v) for v in x.values())
    if isinstance(x, list):
        return any(_has_nested_cert(v) for v in x)
    return False


def _action_risks(action_stmts: list[dict[str, Any]], pb: dict[str, Any]) -> tuple[bool, bool, bool]:
    """Return `(has_cap_risk, has_timer_arm, has_arith_cert)` for an action."""
    cap_ops = _action_cap_risk_ops(action_stmts, pb)
    has_arm = any(s['kind'] == 'arm_timer' for s in action_stmts)
    has_cert = _has_nested_cert(action_stmts)
    return bool(cap_ops), has_arm, has_cert


def _guard_may_overflow(expr: Any, helpers: dict[str, Any], _seen: set[str] | None = None) -> bool:
    """Return True if any non-certified `rt_arith` (`add`/`sub`/`mul`) is reachable from `expr`."""
    if _seen is None:
        _seen = set()
    if isinstance(expr, dict):
        k = expr.get('kind')
        if k == 'rt_arith' and not expr.get('certified') and expr.get('op') in ('add', 'sub', 'mul'):
            return True
        if k == 'helper_call':
            cn = expr.get('callee', '')
            if cn in helpers and cn not in _seen:
                _seen.add(cn)
                if _guard_may_overflow(helpers[cn].get('expr'), helpers, _seen):
                    return True
        return any(_guard_may_overflow(v, helpers, _seen) for v in expr.values())
    if isinstance(expr, list):
        return any(_guard_may_overflow(v, helpers, _seen) for v in expr)
    return False


def _action_has_nested_concat(action_stmts: list[dict[str, Any]], pb: dict[str, Any]) -> bool:
    etmpls = pb.get('etmpls', {})
    def _depth(x: Any) -> int:
        if isinstance(x, dict):
            k = x.get('kind')
            if k == 'rt_concat':
                return 1 + max((_depth(p) for p in x.get('parts', [])), default=0)
            if k == 'call_etmpl' and x.get('callee') in etmpls:
                return _depth(etmpls[x['callee']])
            return max((_depth(v) for v in x.values()), default=0)
        if isinstance(x, list):
            return max((_depth(v) for v in x), default=0)
        return 0
    return _depth(action_stmts) >= 2


def _action_has_emit_ite(action_stmts: list[dict[str, Any]], pb: dict[str, Any]) -> bool:
    etmpls = pb.get('etmpls', {})
    def _has(x: Any) -> bool:
        if isinstance(x, dict):
            if x.get('kind') == 'ite':
                return True
            if x.get('kind') == 'call_etmpl' and x.get('callee') in etmpls:
                return _has(etmpls[x['callee']])
            return any(_has(v) for v in x.values())
        if isinstance(x, list):
            return any(_has(v) for v in x)
        return False
    return _has(action_stmts)


def _render_timed_lean_proof_file(
    *,
    model: dict[str, Any],
    approved_src: str,
    modes: list[str],
    parsed_by_mode: dict[str, dict[str, Any]],
    cert_site_records: list[dict[str, Any]],
) -> tuple[str, list[str]]:
    """Generate decomposed Lean 4.35.0 proofs for a timed extended EFSM module."""
    ref_mode = modes[0]
    ref_parsed = parsed_by_mode[ref_mode]
    pb = ref_parsed['parsed_bodies']
    tb = ref_parsed['tables']
    ti_info = pb['timer_info'] or {
        'num_timers': 0, 'timer_events': [], 'timer_names': [],
        'due_gt_strict': True, 'tie_break_lt': True, 'max_timer_steps': 0,
        'expiring_cancels_active': True,
    }
    pfx_u = ref_parsed['module_prefix'].upper()
    byte_cap = _macro_int(ref_parsed['build_config']['macros'], f'{pfx_u}_BYTE_CAP', 6600)
    bvar_caps: list[int] = pb['bvar_caps']
    num_timers = int(ti_info['num_timers'])
    timer_events: list[int] = list(ti_info['timer_events'])
    timer_names: list[str] = list(ti_info['timer_names'])

    var_names = list(model.get('variables', {}).keys())
    svar_ir_slots: list[int] = []
    bvar_ir_slots: list[int] = []
    for gi, vn in enumerate(var_names):
        vt = model['variables'][vn]['type']
        if vt == 'bytes':
            bvar_ir_slots.append(gi)
        elif vt in ('int', 'bool', 'seq32'):
            svar_ir_slots.append(gi)
        else:
            raise ValueError(f'Unsupported variable type {vt!r} for {vn}')
    num_svars = len(svar_ir_slots)
    num_bvars = len(bvar_ir_slots)

    state_names = list(model['states'])
    num_states = len(state_names)
    event_names = list(model['events'].keys())
    num_events = len(event_names)
    rules = list(model.get('transitions', []))
    approved_defs = [f'Approved.{n}' for n in _extract_approved_expr_names(approved_src)]
    ir_simp = ', '.join(approved_defs) + (', ' if approved_defs else '')

    # Build transitive dependency map of `Approved.e*` and `Approved.rule_*` defs
    # so each theorem's `simp only` only unfolds the definitions it actually uses.
    _def_bodies: dict[str, str] = {}
    _cur_def: str | None = None
    _cur_buf: list[str] = []
    for _ln in approved_src.splitlines():
        _m = re.match(r'^def\s+([A-Za-z0-9_]+)\b', _ln)
        if _m:
            if _cur_def is not None:
                _def_bodies[_cur_def] = '\n'.join(_cur_buf)
            _cur_def = _m.group(1)
            _cur_buf = [_ln]
        elif _cur_def is not None:
            if _ln.startswith('theorem ') or _ln.startswith('end ') or _ln.startswith('namespace '):
                _def_bodies[_cur_def] = '\n'.join(_cur_buf)
                _cur_def = None
                _cur_buf = []
            else:
                _cur_buf.append(_ln)
    if _cur_def is not None:
        _def_bodies[_cur_def] = '\n'.join(_cur_buf)

    _ident_re = re.compile(r'\b(e\d+|rule_\d+)\b')
    _inv_roots = [m.group(1) for m in _ident_re.finditer(_def_bodies.get('model', '')) if m.group(1).startswith('e')]

    def _scoped_ir_simp(roots: list[str], *, include_invs: bool = False) -> str:
        stack = list(roots) + (_inv_roots if include_invs else [])
        seen: set[str] = set()
        while stack:
            nm = stack.pop()
            if nm in seen or nm not in _def_bodies:
                continue
            seen.add(nm)
            for ref in _ident_re.findall(_def_bodies[nm]):
                if ref not in seen:
                    stack.append(ref)
        ordered = [f'Approved.{n}' for n in sorted(seen, key=lambda s: (0 if s.startswith('e') else 1, int(s.split('_')[-1].lstrip('e'))))]
        return ', '.join(ordered) + (', ' if ordered else '')

    inv_ir_simp = _scoped_ir_simp([], include_invs=True)

    ev_kinds = [row[:tb['event_nfields'][ei]] for ei, row in enumerate(tb.get('event_kinds', []))]
    ev_nfields = tb.get('event_nfields', [])
    ev_origin = tb.get('event_origin', [])
    timer_event_to_ti = {ev: idx for idx, ev in enumerate(timer_events)}

    # Build state relation clauses (scalars: int/bool/seq32 + bytes + timers with cToIr permutation)
    var_types = [model['variables'][vn]['type'] for vn in var_names]
    ir_timers = sorted(model.get('timers', {}).keys())
    raw_c_names = list(ti_info.get('timer_names') or [])
    if num_timers == 0:
        c_timers: list[str] = []
    elif num_timers == 1:
        c_timers = list(ir_timers)
    else:
        c_timers = raw_c_names
    c_to_ir_timer = [ir_timers.index(nm) for nm in c_timers] if ir_timers else []
    ir_to_c_timer = [c_timers.index(nm) for nm in ir_timers] if ir_timers else []
    c_to_ir_lean = 'fun i => ' + ''.join(f'if i = {ci} then {ir_i} else ' for ci, ir_i in enumerate(c_to_ir_timer)) + 'i'
    ir_to_c_lean = 'fun j => ' + ''.join(f'if j = {ir_j} then {ci} else ' for ir_j, ci in enumerate(ir_to_c_timer)) + 'j'

    def _svar_clause(ci: int, gi: int) -> str:
        vt = var_types[gi]
        if vt == 'int':
            return f'(c.svars {ci} = s.values.integers {gi} ∧ inI64 (c.svars {ci}))'
        if vt == 'bool':
            return f'(c.svars {ci} = (if s.values.booleans {gi} then 1 else 0) ∧ (c.svars {ci} = 0 ∨ c.svars {ci} = 1))'
        if vt == 'seq32':
            return f'(c.svars {ci} = Int.ofNat (s.values.sequences {gi}).val ∧ 0 ≤ c.svars {ci} ∧ c.svars {ci} < 4294967296)'
        raise ValueError(f'Unsupported scalar var type {vt!r}')

    def _svar_prop_type(ci: int, gi: int) -> str:
        vt = var_types[gi]
        if vt == 'int':
            return f'c.svars {ci} = s.values.integers {gi} ∧ inI64 (c.svars {ci})'
        if vt == 'bool':
            return f'c.svars {ci} = (if s.values.booleans {gi} then 1 else 0) ∧ (c.svars {ci} = 0 ∨ c.svars {ci} = 1)'
        if vt == 'seq32':
            return f'c.svars {ci} = Int.ofNat (s.values.sequences {gi}).val ∧ 0 ≤ c.svars {ci} ∧ c.svars {ci} < 4294967296'
        raise ValueError(f'Unsupported scalar var type {vt!r}')

    sv_clauses = ' ∧ '.join(_svar_clause(ci, gi) for ci, gi in enumerate(svar_ir_slots)) or 'True'
    bv_clauses = ' ∧ '.join(
        f'(c.bvars {ci} = s.values.buffers {gi} ∧ (c.bvars {ci}).length ≤ {bvar_caps[ci]})'
        for ci, gi in enumerate(bvar_ir_slots)
    ) or 'True'

    # Unpacking helpers for hrel
    sv_unpack = '\n'.join(
        f'  have hsv_{ci} : {_svar_prop_type(ci, gi)} := ' +
        ('hrel.2.2.2.1' if num_svars == 1 else
         ('hrel.2.2.2.1' + '.2' * ci + ('.1' if ci < num_svars - 1 else '')))
        for ci, gi in enumerate(svar_ir_slots)
    )
    bv_unpack = '\n'.join(
        f'  have hbv_{ci} : c.bvars {ci} = s.values.buffers {gi} ∧ (c.bvars {ci}).length ≤ {bvar_caps[ci]} := ' +
        ('hrel.2.2.2.2.1' if num_bvars == 1 else
         ('hrel.2.2.2.2.1' + '.2' * ci + ('.1' if ci < num_bvars - 1 else '')))
        for ci, gi in enumerate(bvar_ir_slots)
    )
    sv_eq_rws = [f'hsv_{ci}.1' for ci in range(num_svars)]
    bv_eq_rws = [f'hbv_{ci}.1' for ci in range(num_bvars)]
    bv_len_rws = [f'hbv_{ci}.2' for ci in range(num_bvars)]
    val_eq_rws = ', '.join(sv_eq_rws + bv_eq_rws)
    val_eq_suffix = f', {val_eq_rws}' if val_eq_rws else ''
    sv_b_i64_rws = ', '.join(f'hsv_{ci}.2' for ci in range(num_svars))

    # Timer slot helpers
    svar_ne_rws = ', '.join(
        f'show ({i} : Nat) ≠ {j} by decide'
        for i in range(max(num_svars, num_bvars, num_timers, 10))
        for j in range(max(num_svars, num_bvars, num_timers, 10))
        if i != j
    )

    theorems: list[str] = []
    def _add_thm(name: str) -> None:
        theorems.append(name)

    lines: list[str] = [
        'import Approved',
        'import CArtifact',
        '',
        'set_option maxHeartbeats 800000',
        'set_option maxRecDepth 16384',
        'set_option linter.unusedSimpArgs false',
        'set_option linter.unusedVariables false',
        '',
        'namespace TVProof',
        '',
        'open FormalSpecAgent',
        'open FormalSpecAgent.TVRuntime',
        'open FormalSpecAgent.TVExtCore',
        'open FormalSpecAgent.TypedIR',
        'open FormalSpecAgent.TypedMachine',
        'open FormalSpecAgent.BatchMachine',
        'open FormalSpecAgent.BatchTotality',
        'open FormalSpecAgent.TimerRank',
        'open CArtifact',
        '',
        '-- Generic helper lemmas (no protocol logic)',
        'private theorem equalValue_int_eq (a b : Int) :',
        '    TypedIR.equalValue .integer a b = decide (a = b) := rfl',
        '',
        'private theorem equalValue_int_ne (a b : Int) :',
        '    TypedIR.equalValue .integer a b = true ↔ a = b := by',
        '  change decide (a = b) = true ↔ a = b; exact decide_eq_true_iff',
        '',
        'private theorem equalValue_oct_eq (a b : Bytes) :',
        '    TypedIR.equalValue .octets a b = decide (a = b) := rfl',
        '',
        'private theorem equalValue_oct_ne (a b : Bytes) :',
        '    TypedIR.equalValue .octets a b = true ↔ a = b := by',
        '  change decide (a = b) = true ↔ a = b; exact decide_eq_true_iff',
        '',
        'private theorem list_append_eq {α : Type} (a b c d : List α) (h1 : a = c) (h2 : b = d) :',
        '    a ++ b = c ++ d := by rw [h1, h2]',
        '',
        'private theorem int_toNat_lit (n : Nat) : (Int.ofNat n).toNat = n := rfl',
        '',
        'private theorem byte_extract_eq_mod (x : Int) (sh : Nat) (hx : 0 ≤ x) :',
        '    fsaByteExtract x sh = ValueOps.byteMod (x / Int.ofNat (2 ^ sh)) :=',
        '  fsaByteExtract_eq_byteMod x sh hx',
        '',
        'private theorem fsaByteExtract_lit (n : Nat) (hn : n < 256) :',
        '    fsaByteExtract (Int.ofNat n) 0 = ⟨n, hn⟩ := by',
        '  apply Fin.ext; unfold fsaByteExtract; simp [Nat.mod_eq_of_lt hn]',
        '',
        'private theorem fsaConcatv_err_prop (cap : Nat) (parts : List Bytes) (err : Int) (hne : err ≠ FSA_OK) :',
        '    fsaConcatv cap parts err = ([], err) := by',
        '  unfold fsaConcatv; simp [hne]',
        '',
        'private theorem fsaChecksum16v_err_prop (cap : Nat) (parts : List Bytes) (err : Int) (hne : err ≠ FSA_OK) :',
        '    fsaChecksum16v cap parts err = (0, err) := by',
        '  unfold fsaChecksum16v; simp [hne]',
        '',
        '@[simp] private theorem fsa_checksum_nonneg (bs : Bytes) : 0 ≤ ValueOps.checksum bs :=',
        '  (ValueOps.checksum_range bs).1',
        '',
        'private theorem inI64_nat_cast_of_le (n : Nat) (h : n ≤ 65536) : inI64 (Int.ofNat n) := by',
        '  unfold inI64 Int64Min Int64Max; simp only [Int.ofNat_eq_natCast]; omega',
        '',
        '@[simp] private theorem inI64_byteSlice_len (bs : Bytes) (off cnt : Int) (h : bs.length ≤ 65536) :',
        '    -9223372036854775808 ≤ Int.ofNat (byteSlice bs off cnt).length ∧ Int.ofNat (byteSlice bs off cnt).length ≤ 9223372036854775807 := by',
        '  unfold byteSlice; simp only [Int.ofNat_eq_natCast, List.length_take, List.length_drop]; omega',
        '',
        '@[simp] private theorem eval_intLe_eq_true (a b : Expr .integer) (ctx : Context) :',
        '    (TypedIR.eval (.intLe a b) ctx = true) = (TypedIR.eval a ctx ≤ TypedIR.eval b ctx) :=',
        '  propext decide_eq_true_iff',
        '',
        '@[simp] private theorem eval_intGe_eq_true (a b : Expr .integer) (ctx : Context) :',
        '    (TypedIR.eval (.intGe a b) ctx = true) = (TypedIR.eval b ctx ≤ TypedIR.eval a ctx) :=',
        '  propext decide_eq_true_iff',
        '',
        '@[simp] private theorem eval_equal_int_eq_true (a b : Expr .integer) (ctx : Context) :',
        '    (TypedIR.eval (.equal .integer a b) ctx = true) = (TypedIR.eval a ctx = TypedIR.eval b ctx) :=',
        '  propext decide_eq_true_iff',
        '',
        '@[simp] private theorem eval_equal_oct_eq_true (a b : Expr .octets) (ctx : Context) :',
        '    (TypedIR.eval (.equal .octets a b) ctx = true) = (TypedIR.eval a ctx = TypedIR.eval b ctx) :=',
        '  propext decide_eq_true_iff',
        '',
        'private theorem int_beq_eq_decide (a b : Int) : (a == b) = decide (a = b) := by',
        '  cases h : (a == b) <;> simp_all [BEq.beq]',
        '',
        'private theorem eval_intLe_eq_decide (a b : Expr .integer) (ctx : Context) :',
        '    TypedIR.eval (.intLe a b) ctx = decide (TypedIR.eval a ctx ≤ TypedIR.eval b ctx) := by',
        '  change @decide _ _ = @decide _ _; congr 1',
        '',
        'private theorem eval_intGe_eq_decide (a b : Expr .integer) (ctx : Context) :',
        '    TypedIR.eval (.intGe a b) ctx = decide (TypedIR.eval b ctx ≤ TypedIR.eval a ctx) := by',
        '  change @decide _ _ = @decide _ _; congr 1',
        '',
        'private theorem eval_equal_int_eq_decide (a b : Expr .integer) (ctx : Context) :',
        '    TypedIR.eval (.equal .integer a b) ctx = decide (TypedIR.eval a ctx = TypedIR.eval b ctx) := by',
        '  simp only [TypedIR.eval, equalValue_int_eq]',
        '',
        'private theorem eval_equal_oct_eq_decide (a b : Expr .octets) (ctx : Context) :',
        '    TypedIR.eval (.equal .octets a b) ctx = decide (TypedIR.eval a ctx = TypedIR.eval b ctx) := by',
        '  simp only [TypedIR.eval, equalValue_oct_eq]',
        '',
        'private theorem eval_boolAnd (a b : Expr .boolean) (ctx : Context) :',
        '    TypedIR.eval (.boolAnd a b) ctx = (TypedIR.eval a ctx && TypedIR.eval b ctx) := rfl',
        '',
        'private theorem eval_boolOr (a b : Expr .boolean) (ctx : Context) :',
        '    TypedIR.eval (.boolOr a b) ctx = (TypedIR.eval a ctx || TypedIR.eval b ctx) := rfl',
        '',
        'private theorem eval_boolNot (a : Expr .boolean) (ctx : Context) :',
        '    TypedIR.eval (.boolNot a) ctx = !(TypedIR.eval a ctx) := rfl',
        '',
        'private theorem eval_implies (a b : Expr .boolean) (ctx : Context) :',
        '    TypedIR.eval (.implies a b) ctx = (!TypedIR.eval a ctx || TypedIR.eval b ctx) := rfl',
        '',
        'private theorem eval_intLe_as_ge (a b : Expr .integer) (ctx : Context) :',
        '    TypedIR.eval (.intLe a b) ctx = decide ((TypedIR.eval b ctx : Int) ≥ (TypedIR.eval a ctx : Int)) := by',
        '  change @decide _ _ = @decide _ _; congr 1',
        '',
        'private theorem opt_some_bind {α β : Type} (x : α) (f : α → Option β) :',
        '    Option.bind (some x) f = f x := rfl',
        '',
        'private theorem fsaArmTimerVal_zero_ok (nowMs delay : Int) (oldActive : Bool) (oldDue : Int)',
        '    (hpos : 0 < delay) (hsum : inI64 (nowMs + delay)) :',
        '    fsaArmTimerVal nowMs delay 0 oldActive oldDue = (true, nowMs + delay, 0) :=',
        '  fsaArmTimerVal_ok nowMs delay oldActive oldDue hpos hsum',
        '',
        'private theorem fsaArmTimerVal_zero_overflow (nowMs delay : Int) (oldActive : Bool) (oldDue : Int)',
        '    (hpos : 0 < delay) (hnow : inI64 nowMs) (hdel : inI64 delay) (hover : ¬ inI64 (nowMs + delay)) :',
        '    fsaArmTimerVal nowMs delay 0 oldActive oldDue = (oldActive, 0, FSA_ERR_OVERFLOW) :=',
        '  fsaArmTimerVal_overflow nowMs delay oldActive oldDue hpos hnow hdel hover',
        '',
        '@[simp] private theorem decide_eq_true_any {p : Prop} {d : Decidable p} : (@decide p d = true) ↔ p :=',
        '  @decide_eq_true_iff p d',
        '',
        '@[simp] private theorem decide_eq_false_any {p : Prop} {d : Decidable p} : (@decide p d = false) ↔ ¬p :=',
        '  @decide_eq_false_iff_not p d',
        '',
        'private theorem decide_true_eq_prop {p : Prop} {d : Decidable p} : (@decide p d = true) = p :=',
        '  propext (@decide_eq_true_iff p d)',
        '',
        'private theorem decide_false_eq_not {p : Prop} {d : Decidable p} : (@decide p d = false) = ¬p :=',
        '  propext (@decide_eq_false_iff_not p d)',
        '',
        '@[simp] private theorem decide_eq_true_iff_of_eq {p : Prop} {d : Decidable p} : (@decide p d = true) ↔ p :=',
        '  @decide_eq_true_iff p d',
        '',
        'private theorem fsaChecksum16v_zero_ok (cap : Nat) (parts : List Bytes) (h : parts.flatten.length ≤ cap) :',
        '    fsaChecksum16v cap parts 0 = (ValueOps.checksum parts.flatten, 0) :=',
        '  fsaChecksum16v_ok cap parts h',
        '',
        'private theorem nonneg_add_ofNat (a : Int) (b : Nat) (ha : 0 ≤ a) :',
        '    0 ≤ a + Int.ofNat b := by simp only [Int.ofNat_eq_natCast]; omega',
        '',
        '@[simp] private theorem fsaConcatv_ok_err_eq (cap : Nat) (parts : List Bytes) (h : parts.flatten.length ≤ cap) :',
        '    fsaConcatv cap parts FSA_OK = (parts.flatten, FSA_OK) :=',
        '  fsaConcatv_ok cap parts h',
        '',
        'private theorem fsaConcatv_zero_ok (cap : Nat) (parts : List Bytes) (h : parts.flatten.length ≤ cap) :',
        '    fsaConcatv cap parts 0 = (parts.flatten, 0) :=',
        '  fsaConcatv_ok cap parts h',
        '',
        'private theorem opt_match_ite {α β : Type} (p : Prop) [Decidable p] (a b : Option α) (f : α → Option β) :',
        '    (match (if p then a else b), f with | none, _ => none | some x, g => g x) =',
        '    if p then (match a, f with | none, _ => none | some x, g => g x)',
        '    else (match b, f with | none, _ => none | some x, g => g x) := by',
        '  by_cases hp : p <;> simp [hp]',
        '',
        'private theorem opt_match_some {α β : Type} (x : α) (f : α → Option β) :',
        '    (match (some x), f with | none, _ => none | some a, g => g a) = f x := rfl',
        '',
        '-- Compositional fast boolean evaluators for CExtIExpr (zero backtracking)',
        '@[simp] private theorem bind_ite_option {α β : Type} (p : Prop) [Decidable p] (a b : Option α) (f : α → Option β) :',
        '    Option.bind (if p then a else b) f = if p then Option.bind a f else Option.bind b f := by split <;> rfl',
        '@[simp] private theorem ite_ne_zero_one_zero (p : Prop) [Decidable p] : ((if p then (1 : Int) else 0) ≠ 0) ↔ p := by by_cases hp : p <;> simp [hp]',
        '@[simp] private theorem ite_eq_zero_one_zero (p : Prop) [Decidable p] : ((if p then (1 : Int) else 0) = 0) ↔ ¬ p := by by_cases hp : p <;> simp [hp]',
        '@[simp] private theorem ite_bne_zero_one_zero (p : Prop) [Decidable p] : ((if p then (1 : Int) else 0) != 0) = decide p := by by_cases hp : p <;> simp [hp]',
        '@[simp] private theorem ite_beq_zero_one_zero (p : Prop) [Decidable p] : ((if p then (1 : Int) else 0) == 0) = !decide p := by by_cases hp : p <;> simp [hp]',
        'private theorem ite_true_of {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by simp [h]',
        'private theorem ite_some_eq {α : Type} (p : Prop) [Decidable p] (a b : α) : (if p then some a else some b) = some (if p then a else b) := by split <;> rfl',
        'private theorem ite_pair_eq {α β : Type} (p : Prop) [Decidable p] (a b : α) (c d : β) : (if p then (a, c) else (b, d)) = (if p then a else b, if p then c else d) := by split <;> rfl',
        *[
            f'private theorem byteSlice_len_le_{cap} (bs : Bytes) (off : Int) : (byteSlice bs off {cap}).length ≤ {cap} := by unfold byteSlice; simp [List.length_take, Nat.min_le_left]'
            for cap in sorted(set(bvar_caps))
        ],
        'private theorem evalExtI_and_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {pa pb : Bool}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (if pa then 1 else 0, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (if pb then 1 else 0, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.andE a b) = some (if (pa && pb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; cases pa <;> cases pb <;> simp [hb]',
        '',
        'private theorem evalExtI_or_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {pa pb : Bool}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (if pa then 1 else 0, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (if pb then 1 else 0, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.orE a b) = some (if (pa || pb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; cases pa <;> cases pb <;> simp [hb]',
        '',
        'private theorem evalExtI_not_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {pa : Bool}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (if pa then 1 else 0, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.notE a) = some (if (!pa) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; cases pa <;> simp',
        '',
        'private theorem evalExtI_memo_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    (slot : Nat) {a : CExtIExpr} {pa : Bool}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (if pa then 1 else 0, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.memoI slot a) = some (if pa then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; exact ha',
        '',
        'private theorem evalExtI_lit_true {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} :',
        '    evalExtI cfg cap m env FSA_OK (.litInt 1) = some (if true then 1 else 0, FSA_OK) := rfl',
        '',
        'private theorem evalExtI_eq_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.eqE a b) = some (if (va == vb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem evalExtI_ne_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.neE a b) = some (if (va != vb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem evalExtI_gt_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.gtE a b) = some (if (decide (vb < va)) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp',
        '',
        'private theorem evalExtI_memo_int {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    (slot : Nat) {a : CExtIExpr} {va : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.memoI slot a) = some (va, FSA_OK) := by',
        '  unfold evalExtI; exact ha',
        '',
        'private theorem evalExtI_svar_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    (sl : Nat) {pb : Bool} (h : m.svars sl = if pb then 1 else 0) :',
        '    evalExtI cfg cap m env FSA_OK (.stateVar sl) = some (if pb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [h]',
        '',
        'private theorem evalExtI_evInt_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    (sl : Nat) {pb : Bool} (h : env.evInt sl = if pb then 1 else 0) :',
        '    evalExtI cfg cap m env FSA_OK (.evInt sl) = some (if pb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [h]',
        '',
        'private theorem evalExtI_and_bool_sc {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {pa pb : Bool}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (if pa then 1 else 0, FSA_OK))',
        '    (hb : pa = true → evalExtI cfg cap m env FSA_OK b = some (if pb then 1 else 0, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.andE a b) = some (if (pa && pb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; cases pa with',
        '  | false => simp',
        '  | true => simp [hb rfl]; cases pb <;> rfl',
        '',
        'private theorem evalExtI_or_bool_sc {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {pa pb : Bool}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (if pa then 1 else 0, FSA_OK))',
        '    (hb : pa = false → evalExtI cfg cap m env FSA_OK b = some (if pb then 1 else 0, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.orE a b) = some (if (pa || pb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; cases pa with',
        '  | true => simp',
        '  | false => simp [hb rfl]; cases pb <;> rfl',
        '',
        'private theorem evalExtI_ite_bool_sc {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {c t f : CExtIExpr} {pc pt pf : Bool}',
        '    (hc : evalExtI cfg cap m env FSA_OK c = some (if pc then 1 else 0, FSA_OK))',
        '    (ht : pc = true → evalExtI cfg cap m env FSA_OK t = some (if pt then 1 else 0, FSA_OK))',
        '    (hf : pc = false → evalExtI cfg cap m env FSA_OK f = some (if pf then 1 else 0, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.iteE c t f) = some (if (if pc then pt else pf) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [hc]; cases pc with',
        '  | true => simp [ht rfl]',
        '  | false => simp [hf rfl]',
        '',
        'private theorem evalExtI_ite_int_sc {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {c t f : CExtIExpr} {pc : Bool} {vt vf : Int}',
        '    (hc : evalExtI cfg cap m env FSA_OK c = some (if pc then 1 else 0, FSA_OK))',
        '    (ht : pc = true → evalExtI cfg cap m env FSA_OK t = some (vt, FSA_OK))',
        '    (hf : pc = false → evalExtI cfg cap m env FSA_OK f = some (vf, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.iteE c t f) = some (if pc then vt else vf, FSA_OK) := by',
        '  unfold evalExtI; rw [hc]; cases pc with',
        '  | true => simp [ht rfl]',
        '  | false => simp [hf rfl]',
        '',
        'private theorem evalExtI_add_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hva : inI64 va) (hvb : inI64 vb) (hsum : inI64 (va + vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.addE a b) = some (va + vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [hva, hvb, hsum]',
        '',
        'private theorem evalExtI_neg_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {va : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hneg : inI64 (-va)) :',
        '    evalExtI cfg cap m env FSA_OK (.negE a) = some (-va, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; simp [hneg]',
        '',
        'private theorem evalExtI_min_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.minE a b) = some (min va vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [fsaMin_eq_min]',
        '',
        'private theorem evalExtI_rtMul_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hva : inI64 va) (hvb : inI64 vb) (hprod : inI64 (va * vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtMul a b) = some (va * vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  dsimp only [Option.bind, Bind.bind]; rw [fsaMul_no_overflow va vb hva hvb hprod]',
        '',
        'private theorem evalExtI_rtCsum_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtBExpr} {ba : Bytes}',
        '    (ha : evalExtB cfg cap m env FSA_OK a = some (ba, FSA_OK))',
        '    (hcap : ba.length ≤ cap) :',
        '    evalExtI cfg cap m env FSA_OK (.rtCsum a) = some (ValueOps.checksum ba, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]',
        '  simpa using congrArg some (fsaChecksum16v_ok cap [ba] (by simpa using hcap))',
        '',
        'private theorem evalExtI_rtLenCap_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {va : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hle : va ≤ Int.ofNat cap) :',
        '    evalExtI cfg cap m env FSA_OK (.rtLenCap a) = some (va, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [fsaLenCap_ok cap va hle]',
        '',
        'private theorem evalExtB_pack8_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {va : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK)) :',
        '    evalExtB cfg cap m env FSA_OK (.pack8 a) = some (ValueOps.pack8 va, FSA_OK) := by',
        '  unfold evalExtB; rw [ha]; simp [fsaPack8_eq_pack8_all va]',
        '',
        'private theorem evalExtB_pack16_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {va : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK)) :',
        '    evalExtB cfg cap m env FSA_OK (.pack16 a) = some (ValueOps.pack16 va, FSA_OK) := by',
        '  unfold evalExtB; rw [ha]; simp [fsaPack16_eq_pack16_all va]',
        '',
        'private theorem evalExtB_pack32_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {va : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK)) :',
        '    evalExtB cfg cap m env FSA_OK (.pack32 a) = some (ValueOps.pack32 va, FSA_OK) := by',
        '  unfold evalExtB; rw [ha]; simp [fsaPack32_eq_pack32_all va]',
        '',
        'private theorem evalExtBList_nil {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} :',
        '    evalExtBList cfg cap m env FSA_OK [] = some ([], FSA_OK) := rfl',
        '',
        'private theorem evalExtBList_cons {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {b : CExtBExpr} {rest : List CExtBExpr} {bs : Bytes} {bss : List Bytes}',
        '    (hb : evalExtB cfg cap m env FSA_OK b = some (bs, FSA_OK))',
        '    (hr : evalExtBList cfg cap m env FSA_OK rest = some (bss, FSA_OK)) :',
        '    evalExtBList cfg cap m env FSA_OK (b :: rest) = some (bs :: bss, FSA_OK) := by',
        '  unfold evalExtBList; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [hr]',
        '',
        'private theorem evalExtI_rtCsumv_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {ps : List CExtBExpr} {bss : List Bytes}',
        '    (hp : evalExtBList cfg cap m env FSA_OK ps = some (bss, FSA_OK))',
        '    (hcap : bss.flatten.length ≤ cap) :',
        '    evalExtI cfg cap m env FSA_OK (.rtCsumv ps) = some (ValueOps.checksum bss.flatten, FSA_OK) := by',
        '  unfold evalExtI; rw [hp]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaChecksum16v_ok cap bss hcap]',
        '',
        'private theorem evalExtB_concatv_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {ps : List CExtBExpr} {bss : List Bytes}',
        '    (hp : evalExtBList cfg cap m env FSA_OK ps = some (bss, FSA_OK))',
        '    (hcap : bss.flatten.length ≤ cap) :',
        '    evalExtB cfg cap m env FSA_OK (.rtConcatv ps) = some (bss.flatten, FSA_OK) := by',
        '  unfold evalExtB; rw [hp]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaConcatv_ok cap bss hcap]',
        '',
        'private theorem evalExtI_seqLt_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : ValueOps.Seq32}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (Int.ofNat va.val, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (Int.ofNat vb.val, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.seqLt a b) = some (if ValueOps.seqLt va vb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '  have h := fsaSeqLt_eq va vb',
        '  unfold fsaSeqLt at h ⊢; simp only [Int.ofNat_eq_natCast]',
        '  by_cases hc : fsaSeqDist ↑va.val ↑vb.val > 0 ∧ fsaSeqDist ↑va.val ↑vb.val < 2147483648',
        '  · rw [ite_eq_left hc] at h ⊢',
        '    have hv : ValueOps.seqLt va vb = true := by simpa using h.symm',
        '    simp [hv]',
        '  · rw [ite_eq_right hc] at h ⊢',
        '    have hv : ValueOps.seqLt va vb = false := by simpa using h.symm',
        '    simp [hv]',
        '',
        'private theorem evalExtI_seqLe_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : ValueOps.Seq32}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (Int.ofNat va.val, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (Int.ofNat vb.val, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.seqLe a b) = some (if ValueOps.seqLe va vb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '  have h := fsaSeqLe_eq va vb',
        '  unfold fsaSeqLe at h ⊢; simp only [Int.ofNat_eq_natCast]',
        '  by_cases hc : fsaSeqDist ↑va.val ↑vb.val < 2147483648',
        '  · rw [ite_eq_left hc] at h ⊢',
        '    have hv : ValueOps.seqLe va vb = true := by simpa using h.symm',
        '    simp [hv]',
        '  · rw [ite_eq_right hc] at h ⊢',
        '    have hv : ValueOps.seqLe va vb = false := by simpa using h.symm',
        '    simp [hv]',
        '',
        'private theorem evalExtI_seqComparable_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : ValueOps.Seq32}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (Int.ofNat va.val, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (Int.ofNat vb.val, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.seqComparable a b) = some (if ValueOps.seqComparable va vb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '  have h := fsaSeqComparable_eq va vb',
        '  unfold fsaSeqComparable at h ⊢; simp only [Int.ofNat_eq_natCast]',
        '  by_cases hc : fsaSeqDist ↑va.val ↑vb.val ≠ 2147483648',
        '  · rw [ite_eq_left hc] at h ⊢',
        '    have hv : ValueOps.seqComparable va vb = true := by simpa using h.symm',
        '    simp [hv]',
        '  · rw [ite_eq_right hc] at h ⊢',
        '    have hv : ValueOps.seqComparable va vb = false := by simpa using h.symm',
        '    simp [hv]',
        '',
        'private theorem evalExtI_seqAdd_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va : ValueOps.Seq32} {vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (Int.ofNat va.val, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.seqAdd a b) = some (Int.ofNat (ValueOps.seqAdd va vb).val, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  dsimp only [Option.bind, Bind.bind]; simp only [Int.ofNat_eq_natCast]; rw [fsaSeqAdd_eq va vb]',
        '',
        'private theorem evalExtI_seqDist_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : ValueOps.Seq32}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (Int.ofNat va.val, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (Int.ofNat vb.val, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.seqDist a b) = some (ValueOps.seqDistance va vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  dsimp only [Option.bind, Bind.bind]; simp only [Int.ofNat_eq_natCast]; rw [fsaSeqDist_eq va vb]',
        '',
        'private theorem fsaTruncU_seq32 (x : ValueOps.Seq32) : fsaTruncU 4294967296 (x.val : Int) = (x.val : Int) := by',
        '  unfold fsaTruncU; simp only [show ¬(4294967296 = 0) by decide, ↓reduceIte, Int.ofNat_eq_natCast]',
        '  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr x.isLt)',
        '',
        'private theorem seqDistance_ge_i64 (a b : ValueOps.Seq32) : -9223372036854775808 ≤ ValueOps.seqDistance a b := by',
        '  unfold ValueOps.seqDistance',
        '  have h0 := Int.emod_nonneg ((b.val : Int) - (a.val : Int)) (by decide : (4294967296 : Int) ≠ 0); omega',
        'private theorem seqDistance_le_i64 (a b : ValueOps.Seq32) : ValueOps.seqDistance a b ≤ 9223372036854775807 := by',
        '  unfold ValueOps.seqDistance',
        '  have h1 := Int.emod_lt_of_pos ((b.val : Int) - (a.val : Int)) (by decide : (0 : Int) < 4294967296); omega',
        'private theorem seqAdd_lt_mod (a : ValueOps.Seq32) (d : Int) : Int.ofNat (ValueOps.seqAdd a d).val < 4294967296 :=',
        '  Int.ofNat_lt.mpr (ValueOps.seqAdd a d).isLt',
        'private theorem seqAdd_nonneg (a : ValueOps.Seq32) (d : Int) : 0 ≤ Int.ofNat (ValueOps.seqAdd a d).val :=',
        '  Int.natCast_nonneg _',
        '',
        'private theorem evalExtB_rtSlice_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtBExpr} {off cnt : CExtIExpr} {ba : Bytes} {vo vc : Int}',
        '    (ha : evalExtB cfg cap m env FSA_OK a = some (ba, FSA_OK))',
        '    (ho : evalExtI cfg cap m env FSA_OK off = some (vo, FSA_OK))',
        '    (hc : evalExtI cfg cap m env FSA_OK cnt = some (vc, FSA_OK))',
        '    (hcap : ba.length ≤ cap) :',
        '    evalExtB cfg cap m env FSA_OK (.rtSlice a off cnt) = some (byteSlice ba vo vc, FSA_OK) := by',
        '  unfold evalExtB; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hc]',
        '  dsimp only [Option.bind, Bind.bind]; rw [fsaSliceSub_eq_byteSlice cap ba vo vc hcap]',
        '',
        'private theorem evalExtI_rtAt_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtBExpr} {off : CExtIExpr} {ba : Bytes} {vo : Int}',
        '    (ha : evalExtB cfg cap m env FSA_OK a = some (ba, FSA_OK))',
        '    (ho : evalExtI cfg cap m env FSA_OK off = some (vo, FSA_OK))',
        '    (hcap : ba.length ≤ cap) :',
        '    evalExtI cfg cap m env FSA_OK (.rtAt a off) = some (FormalSpecAgent.byteAt ba vo, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]',
        '  dsimp only [Option.bind, Bind.bind]; rw [fsaAtOrZero_eq_byteAt cap ba vo hcap]',
        '',
        'private theorem evalExtI_rtU16be_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtBExpr} {off : CExtIExpr} {ba : Bytes} {vo : Int}',
        '    (ha : evalExtB cfg cap m env FSA_OK a = some (ba, FSA_OK))',
        '    (ho : evalExtI cfg cap m env FSA_OK off = some (vo, FSA_OK))',
        '    (hcap : ba.length ≤ cap) (h1 : inI64 (vo + 1)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtU16be a off) =',
        '    some (FormalSpecAgent.byteAt ba vo * 256 + FormalSpecAgent.byteAt ba (vo + 1), FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]',
        '  dsimp only [Option.bind, Bind.bind]; rw [fsaReadU16be_ok cap ba vo hcap h1]',
        '',
        'private theorem evalExtI_rtU32be_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtBExpr} {off : CExtIExpr} {ba : Bytes} {vo : Int}',
        '    (ha : evalExtB cfg cap m env FSA_OK a = some (ba, FSA_OK))',
        '    (ho : evalExtI cfg cap m env FSA_OK off = some (vo, FSA_OK))',
        '    (hcap : ba.length ≤ cap) (h1 : inI64 (vo + 1)) (h2 : inI64 (vo + 2)) (h3 : inI64 (vo + 3)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtU32be a off) =',
        '    some ((FormalSpecAgent.byteAt ba vo * 256 + FormalSpecAgent.byteAt ba (vo + 1)) * 65536 +',
        '          (FormalSpecAgent.byteAt ba (vo + 2) * 256 + FormalSpecAgent.byteAt ba (vo + 3)), FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]',
        '  dsimp only [Option.bind, Bind.bind]; rw [fsaReadU32be_ok cap ba vo hcap h1 h2 h3]',
        '',
        'private theorem evalExtI_rtAdd_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hsum : inI64 (va + vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtAdd a b) = some (va + vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  dsimp only [Option.bind, Bind.bind]; rw [fsaAdd_no_overflow va vb hsum]',
        '',
        'private theorem evalExtI_rtSub_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hdiff : inI64 (va - vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtSub a b) = some (va - vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  dsimp only [Option.bind, Bind.bind]; rw [fsaSub_no_overflow va vb hdiff]',
        '',
        'private theorem evalExtI_sub_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hva : inI64 va) (hvb : inI64 vb) (hdiff : inI64 (va - vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.subE a b) = some (va - vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  simp [hva, hvb, hdiff]',
        '',
        'private theorem evalExtI_mul_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hva : inI64 va) (hvb : inI64 vb) (hprod : inI64 (va * vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.mulE a b) = some (va * vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  simp [hva, hvb, hprod]',
        '',
        'private theorem evalExtI_truncU_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    (modulus : Nat) {a : CExtIExpr} {va : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.truncU modulus a) = some (fsaTruncU modulus va, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; rfl',
        '',
        'private theorem evalExtI_bitAndU32_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.bitAndU32 a b) = some (fsaBitAndU32 va vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem evalExtI_bitAndU64_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.bitAndU64 a b) = some (fsaBitAndU64 va vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem evalExtI_shr_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    (sh : Nat) {a : CExtIExpr} {va : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.shr a sh) = some (fsaShr va sh, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; rfl',
        '',
        'private theorem evalExtI_shl_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    (sh : Nat) {a : CExtIExpr} {va : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.shl a sh) = some (fsaShl va sh, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; rfl',
        '',
        'private theorem evalExtI_bitOr_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.bitOr a b) = some (fsaBitOr va vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem evalExtI_notE_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {va : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.notE a) = some (if va == 0 then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; rfl',
        '',
        'private theorem evalExtI_andE_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.andE a b) = some (if va == 0 then 0 else if vb != 0 then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]',
        '  by_cases h : va = 0',
        '  · simp [h]',
        '  · simp [h, hb]',
        '',
        'private theorem evalExtI_orE_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.orE a b) = some (if va != 0 then 1 else if vb != 0 then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]',
        '  by_cases h : va = 0',
        '  · simp [h, hb]',
        '  · simp [h]',
        '',
        'private theorem evalExtI_eqE_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.eqE a b) = some (if va == vb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem evalExtI_neE_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.neE a b) = some (if va != vb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem evalExtI_ltE_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.ltE a b) = some (if va < vb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem evalExtI_leE_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.leE a b) = some (if va ≤ vb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem evalExtI_gtE_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.gtE a b) = some (if va > vb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem evalExtI_geE_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.geE a b) = some (if va ≥ vb then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '',
        'private theorem fin256_mk_congr {a b : Nat} (ha : a < 256) (hb : b < 256) (h : a = b) :',
        '    (⟨a, ha⟩ : Fin 256) = ⟨b, hb⟩ := Fin.ext h',
        '',
        'private theorem byteMod_eq_emod (x : Int) :',
        '    Int.ofNat (ValueOps.byteMod x).val = x % 256 := by',
        '  unfold ValueOps.byteMod; dsimp only',
        '  have h1 : 0 ≤ x % 256 := Int.emod_nonneg x (by decide)',
        '  have h2 : x % 256 < 256 := Int.emod_lt_of_pos x (by decide)',
        '  rw [Nat.mod_eq_of_lt (by omega : (x % 256).toNat < 256)]',
        '  exact Int.toNat_of_nonneg h1',
        '',
        'private theorem byteAt_pack32_0 (v : Int) :',
        '    byteAt (ValueOps.pack32 v) 0 = (v / 16777216) % 256 := by',
        '  unfold byteAt ValueOps.pack32',
        '  simp only [show ¬((0 : Int) < 0) by decide, ↓reduceIte, show (0 : Int).toNat = 0 from rfl, List.getD_cons_zero]',
        '  exact byteMod_eq_emod _',
        '',
        'private theorem byteAt_pack32_1 (v : Int) :',
        '    byteAt (ValueOps.pack32 v) 1 = (v / 65536) % 256 := by',
        '  unfold byteAt ValueOps.pack32',
        '  simp only [show ¬((1 : Int) < 0) by decide, ↓reduceIte, show (1 : Int).toNat = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero]',
        '  exact byteMod_eq_emod _',
        '',
        'private theorem byteAt_pack32_2 (v : Int) :',
        '    byteAt (ValueOps.pack32 v) 2 = (v / 256) % 256 := by',
        '  unfold byteAt ValueOps.pack32',
        '  simp only [show ¬((2 : Int) < 0) by decide, ↓reduceIte, show (2 : Int).toNat = 2 from rfl, List.getD_cons_succ, List.getD_cons_zero]',
        '  exact byteMod_eq_emod _',
        '',
        'private theorem byteAt_pack32_3 (v : Int) :',
        '    byteAt (ValueOps.pack32 v) 3 = v % 256 := by',
        '  unfold byteAt ValueOps.pack32',
        '  simp only [show ¬((3 : Int) < 0) by decide, ↓reduceIte, show (3 : Int).toNat = 3 from rfl, List.getD_cons_succ, List.getD_cons_zero]',
        '  exact byteMod_eq_emod _',
        '',
        'private theorem byteAt_pack16_0 (v : Int) :',
        '    byteAt (ValueOps.pack16 v) 0 = (v / 256) % 256 := by',
        '  unfold byteAt ValueOps.pack16',
        '  simp only [show ¬((0 : Int) < 0) by decide, ↓reduceIte, show (0 : Int).toNat = 0 from rfl, List.getD_cons_zero]',
        '  exact byteMod_eq_emod _',
        '',
        'private theorem byteAt_pack16_1 (v : Int) :',
        '    byteAt (ValueOps.pack16 v) 1 = v % 256 := by',
        '  unfold byteAt ValueOps.pack16',
        '  simp only [show ¬((1 : Int) < 0) by decide, ↓reduceIte, show (1 : Int).toNat = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero]',
        '  exact byteMod_eq_emod _',
        '',
        'private theorem byteAt_pack8_0 (v : Int) :',
        '    byteAt (ValueOps.pack8 v) 0 = v % 256 := by',
        '  unfold byteAt ValueOps.pack8',
        '  simp only [show ¬((0 : Int) < 0) by decide, ↓reduceIte, show (0 : Int).toNat = 0 from rfl, List.getD_cons_zero]',
        '  exact byteMod_eq_emod _',
        '',
        'private theorem byteAt_mul16_div256_mod256 (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 255) :',
        '    (x * 16) / 256 % 256 = x / 16 := by omega',
        '',
        'private theorem fsaBitAndU32_255_eq (x : Int) (hx : 0 ≤ x) :',
        '    fsaBitAndU32 x 255 = x % 256 := by',
        '  unfold fsaBitAndU32',
        '  have h1 : (255 : Int).toNat % 4294967296 = 2 ^ 8 - 1 := by decide',
        '  change Int.ofNat ((x.toNat % 4294967296) &&& ((255 : Int).toNat % 4294967296)) = x % 256',
        '  rw [h1, Nat.and_two_pow_sub_one_eq_mod]',
        '  have hx\' : (x.toNat : Int) = x := Int.toNat_of_nonneg hx',
        '  rw [Int.ofNat_eq_natCast, ← hx\']',
        '  simp only [show 2 ^ 8 = 256 by decide]; omega',
        '',
        'private theorem fsaBitAndU32_nonneg (a b : Int) : 0 ≤ fsaBitAndU32 a b := by',
        '  unfold fsaBitAndU32; simp only [Int.ofNat_eq_natCast]; omega',
        '',
        'private theorem fsaBitAndU32_255_le (a : Int) : fsaBitAndU32 a 255 ≤ 255 := by',
        '  unfold fsaBitAndU32',
        '  have h1 : (255 : Int).toNat % 4294967296 = 2 ^ 8 - 1 := by decide',
        '  change Int.ofNat ((a.toNat % 4294967296) &&& ((255 : Int).toNat % 4294967296)) ≤ 255',
        '  rw [h1, Nat.and_two_pow_sub_one_eq_mod, Int.ofNat_eq_natCast]',
        '  simp only [show 2 ^ 8 = 256 by decide]; omega',
        '',
        'private theorem fsaShr_truncU32_eq (v : Int) (sh : Nat) :',
        '    fsaShr (fsaTruncU 4294967296 v) sh = (v % 4294967296) / Int.ofNat (2 ^ sh) := by',
        '  unfold fsaShr fsaTruncU',
        '  simp only [show ¬(4294967296 = 0) by decide, ↓reduceIte]',
        '  rw [Nat.shiftRight_eq_div_pow]',
        '  have hnn : 0 ≤ v % 4294967296 := Int.emod_nonneg _ (by decide)',
        '  change Int.ofNat ((v % 4294967296).toNat / 2 ^ sh) = (v % 4294967296) / Int.ofNat (2 ^ sh)',
        '  rw [Int.ofNat_eq_natCast, Int.natCast_ediv]',
        '  exact congrArg (· / Int.ofNat (2 ^ sh)) (Int.toNat_of_nonneg hnn)',
        '',
        'private theorem fsaBitAndU32_255_trunc_eq_byteAt3 (v : Int) :',
        '    fsaBitAndU32 (fsaTruncU 4294967296 v) 255 = byteAt (ValueOps.pack32 v) 3 := by',
        '  rw [byteAt_pack32_3 v, fsaBitAndU32_255_eq _ (by unfold fsaTruncU; simp; exact Int.emod_nonneg _ (by decide))]',
        '  unfold fsaTruncU; simp only [show ¬(4294967296 = 0) by decide, ↓reduceIte, Int.ofNat_eq_natCast]; omega',
        '',
        'private theorem fsaBitAndU32_255_shr8_trunc_eq_byteAt2 (v : Int) :',
        '    fsaBitAndU32 (fsaShr (fsaTruncU 4294967296 v) 8) 255 = byteAt (ValueOps.pack32 v) 2 := by',
        '  rw [byteAt_pack32_2 v, fsaShr_truncU32_eq v 8]',
        '  have hnn : 0 ≤ (v % 4294967296) / Int.ofNat (2 ^ 8) := Int.ediv_nonneg (Int.emod_nonneg _ (by decide)) (by decide)',
        '  rw [fsaBitAndU32_255_eq _ hnn]; simp only [show Int.ofNat (2 ^ 8) = 256 by decide]; omega',
        '',
        'private theorem fsaBitAndU32_255_shr16_trunc_eq_byteAt1 (v : Int) :',
        '    fsaBitAndU32 (fsaShr (fsaTruncU 4294967296 v) 16) 255 = byteAt (ValueOps.pack32 v) 1 := by',
        '  rw [byteAt_pack32_1 v, fsaShr_truncU32_eq v 16]',
        '  have hnn : 0 ≤ (v % 4294967296) / Int.ofNat (2 ^ 16) := Int.ediv_nonneg (Int.emod_nonneg _ (by decide)) (by decide)',
        '  rw [fsaBitAndU32_255_eq _ hnn]; simp only [show Int.ofNat (2 ^ 16) = 65536 by decide]; omega',
        '',
        'private theorem fsaBitAndU32_255_shr24_trunc_eq_byteAt0 (v : Int) :',
        '    fsaBitAndU32 (fsaShr (fsaTruncU 4294967296 v) 24) 255 = byteAt (ValueOps.pack32 v) 0 := by',
        '  rw [byteAt_pack32_0 v, fsaShr_truncU32_eq v 24]',
        '  have hnn : 0 ≤ (v % 4294967296) / Int.ofNat (2 ^ 24) := Int.ediv_nonneg (Int.emod_nonneg _ (by decide)) (by decide)',
        '  rw [fsaBitAndU32_255_eq _ hnn]; simp only [show Int.ofNat (2 ^ 24) = 16777216 by decide]; omega',
        '',
        'private theorem evalExtI_locInt_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (id : Nat) :',
        '    evalExtI cfg cap m env FSA_OK (.locInt id) = some (env.locInt id, FSA_OK) := rfl',
        '',
        'private theorem evalExtB_locBytes_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (id : Nat) :',
        '    evalExtB cfg cap m env FSA_OK (.locBytes id) = some (env.locBytes id, FSA_OK) := rfl',
        '',
        'private theorem evalExtI_svar_val {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (sl : Nat) {v : Int}',
        '    (h : m.svars sl = v) : evalExtI cfg cap m env FSA_OK (.stateVar sl) = some (v, FSA_OK) := by',
        '  rw [← h]; rfl',
        '',
        'private theorem evalExtI_locInt_val {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (id : Nat) {v : Int}',
        '    (h : env.locInt id = v) : evalExtI cfg cap m env FSA_OK (.locInt id) = some (v, FSA_OK) := by',
        '  rw [← h]; rfl',
        '',
        'private theorem evalExtI_evInt_val {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (sl : Nat) {v : Int}',
        '    (h : env.evInt sl = v) : evalExtI cfg cap m env FSA_OK (.evInt sl) = some (v, FSA_OK) := by',
        '  rw [← h]; rfl',
        '',
        'private theorem evalExtB_bvar_val {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (sl : Nat) {bs : Bytes}',
        '    (h : m.bvars sl = bs) : evalExtB cfg cap m env FSA_OK (.bvar sl) = some (bs, FSA_OK) := by',
        '  rw [← h]; rfl',
        '',
        'private theorem evalExtB_locBytes_val {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (id : Nat) {bs : Bytes}',
        '    (h : env.locBytes id = bs) : evalExtB cfg cap m env FSA_OK (.locBytes id) = some (bs, FSA_OK) := by',
        '  rw [← h]; rfl',
        '',
        'private theorem evalExtB_evBytes_val {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (sl : Nat) {bs : Bytes}',
        '    (h : env.evBytes sl = bs) : evalExtB cfg cap m env FSA_OK (.evBytes sl) = some (bs, FSA_OK) := by',
        '  rw [← h]; rfl',
        '',
        'private theorem evalExtI_rtAddCert_strict {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int} (hs : cfg.strictArith = true)',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hsum : inI64 (va + vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtAddCert a b) = some (va + vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  simp only [Option.bind, Bind.bind, hs, ↓reduceIte]; rw [fsaAdd_no_overflow va vb hsum]',
        '',
        'private theorem evalExtI_rtAddCert_fast {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int} (hs : cfg.strictArith = false)',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hva : inI64 va) (hvb : inI64 vb) (hsum : inI64 (va + vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtAddCert a b) = some (va + vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  simp only [Option.bind, Bind.bind, hs, Bool.false_eq_true, ↓reduceIte]; exact (fsaAddCertFast_eq_fsaAdd va vb hva hvb hsum).1',
        '',
        'private theorem evalExtI_rtSubCert_strict {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int} (hs : cfg.strictArith = true)',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hdiff : inI64 (va - vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtSubCert a b) = some (va - vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  simp only [Option.bind, Bind.bind, hs, ↓reduceIte]; rw [fsaSub_no_overflow va vb hdiff]',
        '',
        'private theorem evalExtI_rtSubCert_fast {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int} (hs : cfg.strictArith = false)',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hva : inI64 va) (hvb : inI64 vb) (hdiff : inI64 (va - vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtSubCert a b) = some (va - vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  simp only [Option.bind, Bind.bind, hs, Bool.false_eq_true, ↓reduceIte]; exact (fsaSubCertFast_eq_fsaSub va vb hva hvb hdiff).1',
        '',
        'private theorem evalExtI_rtMulCert_strict {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int} (hs : cfg.strictArith = true)',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hva : inI64 va) (hvb : inI64 vb) (hprod : inI64 (va * vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtMulCert a b) = some (va * vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  simp only [Option.bind, Bind.bind, hs, ↓reduceIte]; rw [fsaMul_no_overflow va vb hva hvb hprod]',
        '',
        'private theorem evalExtI_rtMulCert_fast {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int} (hs : cfg.strictArith = false)',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hva : inI64 va) (hvb : inI64 vb) (hprod : inI64 (va * vb)) :',
        '    evalExtI cfg cap m env FSA_OK (.rtMulCert a b) = some (va * vb, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  simp only [Option.bind, Bind.bind, hs, Bool.false_eq_true, ↓reduceIte]; exact (fsaMulCertFast_eq_fsaMul va vb hva hvb hprod).1',
        '',
        'private theorem evalExtB_iteB_sc {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {c : CExtIExpr} {t f : CExtBExpr} {pc : Bool} {bt bf : Bytes}',
        '    (hc : evalExtI cfg cap m env FSA_OK c = some (if pc then 1 else 0, FSA_OK))',
        '    (ht : pc = true → evalExtB cfg cap m env FSA_OK t = some (bt, FSA_OK))',
        '    (hf : pc = false → evalExtB cfg cap m env FSA_OK f = some (bf, FSA_OK)) :',
        '    evalExtB cfg cap m env FSA_OK (.iteB c t f) = some (if pc then bt else bf, FSA_OK) := by',
        '  unfold evalExtB; rw [hc]; cases pc with',
        '  | true => simp [ht rfl]',
        '  | false => simp [hf rfl]',
        '',
        'private theorem evalExtPackList_nil {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} :',
        '    evalExtPackList cfg cap m env FSA_OK [] = some ([], FSA_OK) := rfl',
        '',
        'private theorem evalExtPackList_cons {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {ei : CExtIExpr} {sh : Nat} {rest : List (CExtIExpr × Nat)} {ve : Int} {tl : Bytes}',
        '    (he : evalExtI cfg cap m env FSA_OK ei = some (ve, FSA_OK))',
        '    (htl : evalExtPackList cfg cap m env FSA_OK rest = some (tl, FSA_OK)) :',
        '    evalExtPackList cfg cap m env FSA_OK ((ei, sh) :: rest) = some (ValueOps.byteMod (ve / Int.ofNat (2 ^ sh)) :: tl, FSA_OK) := by',
        '  unfold evalExtPackList; rw [he]; dsimp only [Option.bind, Bind.bind]',
        '  rw [htl]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaByteExtract_eq_byteMod_all ve sh]',
        '',
        'private theorem evalExtB_packParts_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {elems : List (CExtIExpr × Nat)} {bs : Bytes}',
        '    (hp : evalExtPackList cfg cap m env FSA_OK elems = some (bs, FSA_OK)) :',
        '    evalExtB cfg cap m env FSA_OK (.packParts elems) = some (bs, FSA_OK) := hp',
        '',
        'private theorem evalExtFields_nil {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} :',
        '    evalExtFields cfg cap m env FSA_OK [] = some ([], FSA_OK) := rfl',
        '',
        'private theorem evalExtFields_cons_i {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {e : CExtIExpr} {rest : List CExtFieldExpr} {v : Int} {tl : List CExtVal}',
        '    (he : evalExtI cfg cap m env FSA_OK e = some (v, FSA_OK))',
        '    (htl : evalExtFields cfg cap m env FSA_OK rest = some (tl, FSA_OK)) :',
        '    evalExtFields cfg cap m env FSA_OK (.iVal e :: rest) = some (.int v :: tl, FSA_OK) := by',
        '  unfold evalExtFields; rw [he]; dsimp only [Option.bind, Bind.bind]; rw [htl]',
        '',
        'private theorem evalExtFields_cons_b {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {e : CExtBExpr} {rest : List CExtFieldExpr} {bs : Bytes} {tl : List CExtVal}',
        '    (he : evalExtB cfg cap m env FSA_OK e = some (bs, FSA_OK))',
        '    (htl : evalExtFields cfg cap m env FSA_OK rest = some (tl, FSA_OK)) :',
        '    evalExtFields cfg cap m env FSA_OK (.bVal e :: rest) = some (.bytes bs :: tl, FSA_OK) := by',
        '  unfold evalExtFields; rw [he]; dsimp only [Option.bind, Bind.bind]; rw [htl]',
        '',
        'private theorem armTimer_ok_of_pos (s : Snapshot) (ti : Nat) (d : Int) (hd : 0 < d) :',
        '    armTimer s ti d = .ok { s with timers := s.timers.filter (fun te => te.timer != ti) ++ [{ timer := ti, due := s.now + d }] } := by',
        '  unfold armTimer; simp [show ¬ d ≤ 0 by omega]',
        '',
        'private theorem eval_intGe_as_le (a b : Expr .integer) (ctx : Context) :',
        '    TypedIR.eval (Expr.intGe a b) ctx = decide (TypedIR.eval b ctx ≤ TypedIR.eval a ctx) := by',
        '  simp only [TypedIR.eval]',
        '',
        'private theorem eval_minimum_eq (a b : Expr .integer) (ctx : Context) :',
        '    TypedIR.eval (Expr.minimum a b) ctx = min (TypedIR.eval a ctx) (TypedIR.eval b ctx) := rfl',
        '',
        'private theorem eval_choose_eq {k : Kind} (c : Expr .boolean) (t f : Expr k) (ctx : Context) :',
        '    TypedIR.eval (Expr.choose k c t f) ctx = if TypedIR.eval c ctx = true then TypedIR.eval t ctx else TypedIR.eval f ctx := rfl',
        '',
        'private theorem eval_add_eq (a b : Expr .integer) (ctx : Context) :',
        '    TypedIR.eval (Expr.add a b) ctx = TypedIR.eval a ctx + TypedIR.eval b ctx := rfl',
        '',
        'private theorem eval_sub_eq (a b : Expr .integer) (ctx : Context) :',
        '    TypedIR.eval (Expr.sub a b) ctx = TypedIR.eval a ctx - TypedIR.eval b ctx := rfl',
        '',
        'private theorem eval_mul_eq (a b : Expr .integer) (ctx : Context) :',
        '    TypedIR.eval (Expr.mul a b) ctx = TypedIR.eval a ctx * TypedIR.eval b ctx := rfl',
        '',
        'private theorem fin256_mk_eq_ofNat (a : Nat) (h : a % 256 < 256) :',
        '    (⟨a % 256, h⟩ : Fin 256) = Fin.ofNat 256 a := by',
        '  apply Fin.ext; simp [Fin.ofNat]',
        '',
        'private theorem ite_one_zero_beq_zero {p : Prop} [Decidable p] :',
        '    ((if p then (1 : Int) else 0) == 0) = !decide p := by',
        '  by_cases h : p <;> simp [h]',
        '',
        'private theorem ite_one_zero_bne_zero {p : Prop} [Decidable p] :',
        '    ((if p then (1 : Int) else 0) != 0) = decide p := by',
        '  by_cases h : p <;> simp [h]',
        '',
        'private theorem ite_cond_one_zero_eq_zero {p : Prop} [Decidable p] :',
        '    ((if p then (1 : Int) else 0) = 0) ↔ ¬ p := by by_cases h : p <;> simp [h]',
        '',
        'private theorem ite_cond_zero_eq_zero {p : Prop} [Decidable p] {a : Int} :',
        '    ((if p then (0 : Int) else a) = 0) ↔ (p ∨ a = 0) := by by_cases h : p <;> simp [h]',
        '',
        'private theorem ite_not_cond_zero_eq_zero {p : Prop} [Decidable p] {a : Int} :',
        '    ((if ¬p then (0 : Int) else a) = 0) ↔ (¬p ∨ a = 0) := by by_cases h : p <;> simp [h]',
        '',
        'private theorem checksum_eq_of_eq {a b : Bytes} (h : a = b) :',
        '    ValueOps.checksum a = ValueOps.checksum b := by rw [h]',
        '',
        'private theorem checksum_eq_zero_iff {a b : Bytes} (h : a = b) :',
        '    ValueOps.checksum a = 0 ↔ ValueOps.checksum b = 0 := by rw [h]',
        '',
        'private theorem list_append_congr {α : Type} {a b c d : List α} (h1 : a = c) (h2 : b = d) :',
        '    a ++ b = c ++ d := by rw [h1, h2]',
        '',
        'private theorem list_cons_congr {α : Type} {a b : α} {as bs : List α} (h1 : a = b) (h2 : as = bs) :',
        '    a :: as = b :: bs := by rw [h1, h2]',
        '',
        'private theorem ite_bytes_congr {p q : Prop} [Decidable p] [Decidable q] {a b c d : Bytes}',
        '    (hp : p ↔ q) (h1 : a = c) (h2 : b = d) : (if p then a else b) = (if q then c else d) := by',
        '  by_cases h : p',
        '  · simp [h, hp.mp h, h1]',
        '  · simp [h, mt hp.mpr h, h2]',
        '',
        'private theorem int_div_mod_byte_congr {a b : Int} (h : a = b) :',
        '    (a / 256 % 256).toNat % 256 = (b / 256 % 256).toNat % 256 := by rw [h]',
        '',
        'private theorem int_mod_byte_congr {a b : Int} (h : a = b) :',
        '    (a % 256).toNat % 256 = (b % 256).toNat % 256 := by rw [h]',
        '',
        'private theorem ite_eq_int_congr {p q : Prop} [Decidable p] [Decidable q] {a b c d : Int}',
        '    (hp : p ↔ q) (ht : a = c) (hf : b = d) :',
        '    (if p then a else b) = (if q then c else d) := by',
        '  by_cases h : p',
        '  · rw [ite_eq_left h, ite_eq_left (hp.mp h), ht]',
        '  · rw [ite_eq_right h, ite_eq_right (mt hp.mpr h), hf]',
        '',
        'private theorem fin256_mk_eq_ofNat_any (a : Nat) (h : a < 256) :',
        '    (⟨a, h⟩ : Fin 256) = Fin.ofNat 256 a := by',
        '  apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt h]',
        '',
        'private theorem fin256_ofNat_congr {a b : Nat} (h : a = b) :',
        '    Fin.ofNat 256 a = Fin.ofNat 256 b := by rw [h]',
        '',
        'private theorem nat_toNat_congr {a b : Int} (h : a = b) : a.toNat = b.toNat := by rw [h]',
        'private theorem nat_mod_congr {a b m : Nat} (h : a = b) : a % m = b % m := by rw [h]',
        'private theorem int_mod_congr {a b m : Int} (h : a = b) : a % m = b % m := by rw [h]',
        'private theorem int_div_congr {a b d : Int} (h : a = b) : a / d = b / d := by rw [h]',
        'private theorem int_beq_congr {a b c : Int} (h : a = b) :',
        '    ((a == c) = true) ↔ ((b == c) = true) := by rw [h]',
        '',
        'private theorem fsaArmTimerVal_err_of_ne (nowMs delay err : Int) (oldA : Bool) (oldD : Int)',
        '    (he : err ≠ FSA_OK) : fsaArmTimerVal nowMs delay err oldA oldD = (oldA, oldD, err) := by',
        '  unfold fsaArmTimerVal; simp [he]',
        '',
        'private theorem fsaAssignBvar_err_snd_of_ne (cap : Nat) (old src : Bytes) (err : Int)',
        '    (he : err ≠ FSA_OK) : (fsaAssignBvar cap old src err).snd = err := by',
        '  unfold fsaAssignBvar FSA_OK at *; by_cases h : src.length > cap <;> simp [h, show ¬ err = 0 by omega]',
        '',
        'private theorem fsaAppendBvar_err_of_ne (byteCap cap maxLen : Nat) (old rhs : Bytes) (err : Int)',
        '    (he : err ≠ FSA_OK) : fsaAppendBvar byteCap cap maxLen old rhs err = (old, err) := by',
        '  unfold fsaAppendBvar; simp [he]',
        '',
        'private theorem fsaAdd_err_of_ne (a b err : Int) (he : err ≠ FSA_OK) : (fsaAdd a b err).snd = err := by',
        '  unfold fsaAdd FSA_OK at *; split <;> simp [show ¬ err = 0 by omega]',
        '',
        'private theorem fsaSub_err_of_ne (a b err : Int) (he : err ≠ FSA_OK) : (fsaSub a b err).snd = err := by',
        '  unfold fsaSub FSA_OK at *; split <;> simp [show ¬ err = 0 by omega]',
        '',
        'private theorem fsaMul_err_of_ne (a b err : Int) (he : err ≠ FSA_OK) : (fsaMul a b err).snd = err := by',
        '  unfold fsaMul FSA_OK at *; split <;> simp [show ¬ err = 0 by omega]',
        '',
        'private theorem fsaAtOrZero_err_of_ne (cap : Nat) (a : Bytes) (off err : Int) (he : err ≠ FSA_OK) : (fsaAtOrZero cap a off err).snd = err := by',
        '  unfold fsaAtOrZero FSA_OK at *; split',
        '  · simp [show ¬ err = 0 by omega]',
        '  · split',
        '    · rfl',
        '    · cases a[off.toNat]? <;> rfl',
        '',
        'private theorem fsaReadU16be_err_of_ne (cap : Nat) (a : Bytes) (off err : Int) (he : err ≠ FSA_OK) : (fsaReadU16be cap a off err).snd = err := by',
        '  unfold fsaReadU16be; simp [fsaAtOrZero_err_of_ne _ _ _ _ he, fsaAdd_err_of_ne _ _ _ he, fsaMul_err_of_ne _ _ _ he]',
        '',
        'private theorem fsaReadU32be_err_of_ne (cap : Nat) (a : Bytes) (off err : Int) (he : err ≠ FSA_OK) : (fsaReadU32be cap a off err).snd = err := by',
        '  unfold fsaReadU32be; simp [fsaReadU16be_err_of_ne _ _ _ _ he, fsaAdd_err_of_ne _ _ _ he, fsaMul_err_of_ne _ _ _ he]',
        '',
        'private theorem fsaLenCap_err_of_ne (cap : Nat) (tot err : Int) (he : err ≠ FSA_OK) : (fsaLenCap cap tot err).snd = err := by',
        '  unfold fsaLenCap; simp [he]',
        '',
        'private theorem fsaSliceSub_err_of_ne (cap : Nat) (a : Bytes) (off cnt err : Int) (he : err ≠ FSA_OK) : (fsaSliceSub cap a off cnt err).snd = err := by',
        '  unfold fsaSliceSub FSA_OK at *; by_cases h1 : a.length > cap <;> simp [h1, show ¬ err = 0 by omega]',
        '',
        'private theorem fsaConcatv_err_of_ne (cap : Nat) (parts : List Bytes) (err : Int) (he : err ≠ FSA_OK) : (fsaConcatv cap parts err).snd = err := by',
        '  unfold fsaConcatv; simp [he]',
        '',
        'private theorem fsaChecksum16v_err_of_ne (cap : Nat) (parts : List Bytes) (err : Int) (he : err ≠ FSA_OK) : (fsaChecksum16v cap parts err).snd = err := by',
        '  unfold fsaChecksum16v; simp [he]',
        '',
        'private theorem evalExtRunAction_ok_of_stmts {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {m m1 : CExtMachine} {env : CExtEnv} {em1 : List CEmit} {aidx nextSt : Nat} {stmts : List CExtStmt}',
        '    (ha : cm.actions[aidx]? = some stmts)',
        '    (hs : evalExtStmts cfg cm m env [] FSA_OK stmts = some (m1, em1, FSA_OK))',
        '    (hci : cfg.checkInvariants = false) :',
        '    evalExtRunAction cfg cm m env FSA_OK aidx nextSt = some (true, { m1 with state := nextSt }, em1, FSA_OK) := by',
        '  unfold evalExtRunAction; rw [ha]; dsimp only; rw [hs]; dsimp only [Option.bind, Bind.bind]',
        '  simp [hci, FSA_OK]',
        '',
        'private theorem evalExtRunAction_ok_check_of_stmts {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {m m1 : CExtMachine} {env : CExtEnv} {em1 : List CEmit} {aidx nextSt : Nat} {stmts : List CExtStmt}',
        '    (ha : cm.actions[aidx]? = some stmts)',
        '    (hs : evalExtStmts cfg cm m env [] FSA_OK stmts = some (m1, em1, FSA_OK))',
        '    (hci : cfg.checkInvariants = true)',
        '    (hinv : evalExtInvs cfg cm.byteCap { m1 with state := nextSt } emptyEnv FSA_OK cm.invariants = some (true, FSA_OK)) :',
        '    evalExtRunAction cfg cm m env FSA_OK aidx nextSt = some (true, { m1 with state := nextSt }, em1, FSA_OK) := by',
        '  unfold evalExtRunAction; rw [ha]; dsimp only; rw [hs]; dsimp only [Option.bind, Bind.bind]',
        '  simp only [FSA_OK, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hci]',
        '  have hinv0 : evalExtInvs cfg cm.byteCap { m1 with state := nextSt } emptyEnv 0 cm.invariants = some (true, 0) := hinv',
        '  simp [Option.bind, hinv0]',
        '',
        'private theorem evalExtRunAction_err_of_stmts {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {m m1 : CExtMachine} {env : CExtEnv} {em1 : List CEmit} {aidx nextSt : Nat} {stmts : List CExtStmt} {e1 : Int}',
        '    (ha : cm.actions[aidx]? = some stmts)',
        '    (hs : evalExtStmts cfg cm m env [] FSA_OK stmts = some (m1, em1, e1))',
        '    (hcbe : cm.commitBeforeEmit = true)',
        '    (he : e1 ≠ FSA_OK) :',
        '    evalExtRunAction cfg cm m env FSA_OK aidx nextSt = some (false, m1, [], e1) := by',
        '  unfold evalExtRunAction; rw [ha]; dsimp only; rw [hs]; dsimp only [Option.bind, Bind.bind]',
        '  simp [hcbe, he]',
        '',
        'private theorem evalExtStmts_nil_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hq : Q m emits err) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err [] = some (m1, em1, e1) ∧ Q m1 em1 e1 :=',
        '  ⟨m, emits, err, rfl, hq⟩',
        '',
        'private theorem evalExtStmts_assignSVar_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {slot : Nat} {rhs : CExtIExpr} {rest : List CExtStmt} {v : Int}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : evalExtI cfg cm.byteCap m env FSA_OK rhs = some (v, FSA_OK))',
        '    (hcont : ∀ x, x = v → ∃ m1 em1 e1, evalExtStmts cfg cm (setExtSVar m slot x) env emits FSA_OK rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits FSA_OK (.assignSVar slot rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  unfold evalExtStmts; rw [hr]; dsimp only [Option.bind, Bind.bind]; exact hcont v rfl',
        '',
        'private theorem evalExtStmts_assignBVar_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {slot : Nat} {rhs : CExtBExpr} {rest : List CExtStmt} {bs : Bytes}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : evalExtB cfg cm.byteCap m env FSA_OK rhs = some (bs, FSA_OK))',
        '    (hcap : bs.length ≤ cm.bvarCaps.getD slot 0)',
        '    (hcont : ∀ x, x = bs → ∃ m1 em1 e1, evalExtStmts cfg cm (setExtBVar m slot x) env emits FSA_OK rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits FSA_OK (.assignBVar slot rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  unfold evalExtStmts; rw [hr]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaAssignBvar_ok _ _ _ hcap]; exact hcont bs rfl',
        '',
        'private theorem evalExtStmts_appendBVar_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {slot maxLen : Nat} {rhs : CExtBExpr} {rest : List CExtStmt} {bs : Bytes}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : evalExtB cfg cm.byteCap m env FSA_OK rhs = some (bs, FSA_OK))',
        '    (h1 : (m.bvars slot).length ≤ cm.byteCap)',
        '    (h2 : (m.bvars slot).length + bs.length ≤ cm.byteCap)',
        '    (h3 : min ((m.bvars slot).length + bs.length) maxLen ≤ cm.bvarCaps.getD slot 0)',
        '    (hcont : ∀ x, x = (m.bvars slot ++ bs).take maxLen → ∃ m1 em1 e1, evalExtStmts cfg cm (setExtBVar m slot x) env emits FSA_OK rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits FSA_OK (.appendBVar slot rhs maxLen :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  unfold evalExtStmts; rw [hr]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaAppendBvar_ok _ _ _ _ _ h1 h2 h3]; exact hcont _ rfl',
        '',
        'private theorem evalExtStmts_zeroSVars_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {slots : List Nat} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hcont : ∃ m1 em1 e1, evalExtStmts cfg cm (slots.foldl (fun acc sl => setExtSVar acc sl 0) m) env emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.zeroSVars slots :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  exact hcont',
        '',
        'private theorem evalExtStmts_letInt_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {id : Nat} {rhs : CExtIExpr} {rest : List CExtStmt} {v : Int}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : evalExtI cfg cm.byteCap m env FSA_OK rhs = some (v, FSA_OK))',
        '    (hcont : ∀ x, x = v → ∃ m1 em1 e1, evalExtStmts cfg cm m (setLocInt env id x) emits FSA_OK rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits FSA_OK (.letInt id rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  unfold evalExtStmts; rw [hr]; dsimp only [Option.bind, Bind.bind]; exact hcont v rfl',
        '',
        'private theorem evalExtStmts_letBytes_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {id : Nat} {rhs : CExtBExpr} {rest : List CExtStmt} {bs : Bytes}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : evalExtB cfg cm.byteCap m env FSA_OK rhs = some (bs, FSA_OK))',
        '    (hcont : ∀ x, x = bs → ∃ m1 em1 e1, evalExtStmts cfg cm m (setLocBytes env id x) emits FSA_OK rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits FSA_OK (.letBytes id rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  unfold evalExtStmts; rw [hr]; dsimp only [Option.bind, Bind.bind]; exact hcont bs rfl',
        '',
        'private theorem evalExtStmts_pushEmit_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {msgId : Nat} {fields : List CExtFieldExpr} {rest : List CExtStmt} {fs : List CExtVal}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hf : evalExtFields cfg cm.byteCap m env FSA_OK fields = some (fs, FSA_OK))',
        '    (hcont : ∃ m1 em1 e1, evalExtStmts cfg cm m env (emits ++ [{ msgId := msgId, fields := fs }]) FSA_OK rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits FSA_OK (.pushEmit msgId fields :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  unfold evalExtStmts; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rw [hf]; dsimp only [Option.bind, Bind.bind]',
        '  simp only [ne_eq, not_true_eq_false, ↓reduceIte]; exact hcont',
        '',
        'private theorem evalExtStmts_cancelTimer_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {ti : Nat} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hcont : ∃ m1 em1 e1, evalExtStmts cfg cm (setExtActive m ti false) env emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.cancelTimer ti :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  exact hcont',
        '',
        'private theorem evalExtStmts_armTimer_ok_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {ti : Nat} {delay : CExtIExpr} {rest : List CExtStmt} {vd : Int}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hd : evalExtI cfg cm.byteCap m env FSA_OK delay = some (vd, FSA_OK))',
        '    (hpos : 0 < vd) (hsum : inI64 (m.nowMs + vd))',
        '    (hcont : ∃ m1 em1 e1, evalExtStmts cfg cm (setExtTimer m ti true (m.nowMs + vd)) env emits FSA_OK rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits FSA_OK (.armTimer ti delay :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  unfold evalExtStmts; rw [hd]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaArmTimerVal_ok _ _ _ _ hpos hsum]; exact hcont',
        '',
        'private theorem evalExtStmts_armTimer_ov_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {ti : Nat} {delay : CExtIExpr} {rest : List CExtStmt} {vd : Int}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hd : evalExtI cfg cm.byteCap m env FSA_OK delay = some (vd, FSA_OK))',
        '    (hpos : 0 < vd) (hnow : inI64 m.nowMs) (hdi : inI64 vd) (hov : ¬ inI64 (m.nowMs + vd))',
        '    (hcont : ∃ m1 em1 e1, evalExtStmts cfg cm (setExtTimer m ti (m.active ti) 0) env emits FSA_ERR_OVERFLOW rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits FSA_OK (.armTimer ti delay :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  unfold evalExtStmts; rw [hd]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaArmTimerVal_overflow _ _ _ _ hpos hnow hdi hov]; exact hcont',
        '',
        'private theorem evalExtStmts_pushEmit_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {msgId : Nat} {fields : List CExtFieldExpr} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop} (he : err ≠ FSA_OK)',
        '    (hcont : ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.pushEmit msgId fields :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  unfold evalExtStmts; rw [ite_eq_left he]; exact hcont',
        '',
        'private theorem evalExtStmts_assignSVar_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {slot : Nat} {rhs : CExtIExpr} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : ∃ v, evalExtI cfg cm.byteCap m env err rhs = some (v, err))',
        '    (hcont : ∀ v, ∃ m1 em1 e1, evalExtStmts cfg cm (setExtSVar m slot v) env emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.assignSVar slot rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hr with ⟨v, hv⟩; unfold evalExtStmts; rw [hv]; dsimp only [Option.bind, Bind.bind]; exact hcont v',
        '',
        'private theorem evalExtStmts_assignBVar_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {slot : Nat} {rhs : CExtBExpr} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop} (he : err ≠ FSA_OK)',
        '    (hr : ∃ bs, evalExtB cfg cm.byteCap m env err rhs = some (bs, err))',
        '    (hcont : ∀ bs\', ∃ m1 em1 e1, evalExtStmts cfg cm (setExtBVar m slot bs\') env emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.assignBVar slot rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hr with ⟨bs, hb⟩; unfold evalExtStmts; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaAssignBvar_err_snd_of_ne _ _ _ _ he]; exact hcont (fsaAssignBvar (cm.bvarCaps.getD slot 0) (m.bvars slot) bs err).1',
        '',
        'private theorem evalExtB_pack8_err_of_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr} {v : Int}',
        '    (ha : evalExtI cfg cap m env err a = some (v, err)) (hnn : 0 ≤ v) :',
        '    ∃ x, evalExtB cfg cap m env err (.pack8 a) = some (x, err) := ⟨fsaPack8 v, by simp [evalExtB, ha, hnn]⟩',
        'private theorem evalExtB_pack16_err_of_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr} {v : Int}',
        '    (ha : evalExtI cfg cap m env err a = some (v, err)) (hnn : 0 ≤ v) :',
        '    ∃ x, evalExtB cfg cap m env err (.pack16 a) = some (x, err) := ⟨fsaPack16 v, by simp [evalExtB, ha, hnn]⟩',
        'private theorem evalExtB_pack32_err_of_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr} {v : Int}',
        '    (ha : evalExtI cfg cap m env err a = some (v, err)) (hnn : 0 ≤ v) :',
        '    ∃ x, evalExtB cfg cap m env err (.pack32 a) = some (x, err) := ⟨fsaPack32 v, by simp [evalExtB, ha, hnn]⟩',
        'private theorem evalExtI_addE_err_lit {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (a b : Int)',
        '    (h1 : inI64 a) (h2 : inI64 b) (h3 : inI64 (a + b)) :',
        '    evalExtI cfg cap m env err (.addE (.litInt a) (.litInt b)) = some (a + b, err) := by',
        '  simp [evalExtI, h1, h2, h3]',
        '',
        'private theorem evalExtStmts_appendBVar_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {slot maxLen : Nat} {rhs : CExtBExpr} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop} (he : err ≠ FSA_OK)',
        '    (hr : ∃ bs, evalExtB cfg cm.byteCap m env err rhs = some (bs, err))',
        '    (hcont : ∃ m1 em1 e1, evalExtStmts cfg cm (setExtBVar m slot (m.bvars slot)) env emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.appendBVar slot rhs maxLen :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hr with ⟨bs, hb⟩; unfold evalExtStmts; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaAppendBvar_err_of_ne _ _ _ _ _ _ he]; exact hcont',
        '',
        'private theorem setExtBVar_self (m : CExtMachine) (slot : Nat) :',
        '    setExtBVar m slot (m.bvars slot) = m := by',
        '  cases m; simp only [setExtBVar]; congr; funext j; split <;> simp_all',
        '',
        'private theorem evalExtStmts_ifAppendBVar_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {cond : CExtIExpr} {slot maxLen : Nat} {rhs : CExtBExpr} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop} (he : err ≠ FSA_OK)',
        '    (hc : ∃ vc, evalExtI cfg cm.byteCap m env err cond = some (vc, err))',
        '    (hr : ∃ bs, evalExtB cfg cm.byteCap m env err rhs = some (bs, err))',
        '    (hcont : ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.ifAppendBVar cond slot rhs maxLen :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hc with ⟨vc, hvc⟩; rcases hr with ⟨bs, hbs⟩',
        '  unfold evalExtStmts; rw [hvc]; dsimp only [Option.bind, Bind.bind]',
        '  by_cases hnz : (vc != 0) = true',
        '  · simp only [hnz, ↓reduceIte]; rw [hbs]; dsimp only [Option.bind, Bind.bind]',
        '    rw [fsaAppendBvar_err_of_ne _ _ _ _ _ _ he, setExtBVar_self]; exact hcont',
        '  · simp only [hnz, Bool.false_eq_true, ↓reduceIte]; exact hcont',
        '',
        'private theorem evalExtStmts_ifAppendBVar_err_cond_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {cond : CExtIExpr} {slot maxLen : Nat} {rhs : CExtBExpr} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop} (he : err ≠ FSA_OK)',
        '    (hc : ∃ vc, evalExtI cfg cm.byteCap m env err cond = some (vc, err))',
        '    (hr : ∀ v : Int, v ≠ 0 → ∃ bs, evalExtB cfg cm.byteCap m env err rhs = some (bs, err))',
        '    (hcont : ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.ifAppendBVar cond slot rhs maxLen :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hc with ⟨vc, hvc⟩',
        '  unfold evalExtStmts; rw [hvc]; dsimp only [Option.bind, Bind.bind]',
        '  by_cases hnz : (vc != 0) = true',
        '  · rcases hr vc (by simpa [bne_iff_ne] using hnz) with ⟨bs, hbs⟩',
        '    simp only [hnz, ↓reduceIte]; rw [hbs]; dsimp only [Option.bind, Bind.bind]',
        '    rw [fsaAppendBvar_err_of_ne _ _ _ _ _ _ he, setExtBVar_self]; exact hcont',
        '  · simp only [hnz, Bool.false_eq_true, ↓reduceIte]; exact hcont',
        '',
        'private theorem evalExtI_err_of_any {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr}',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err)) :',
        '    ∃ v, evalExtI cfg cap m env err a = some (v, err) := ha',
        '',
        'private theorem fsaAdd_ok_or_ov (a b : Int) :',
        '    fsaAdd a b FSA_OK = (a + b, FSA_OK) ∨ fsaAdd a b FSA_OK = (0, FSA_ERR_OVERFLOW) := by',
        '  unfold fsaAdd FSA_OK',
        '  split <;> simp',
        '',
        'private theorem fsaAdd_err_of_ne_any (a b err : Int) (hne : err ≠ FSA_OK) :',
        '    (fsaAdd a b err).2 = err := by',
        '  unfold fsaAdd FSA_OK at *; split <;> simp_all',
        '',
        'private theorem fsaSub_ok_or_ov (a b : Int) :',
        '    fsaSub a b FSA_OK = (a - b, FSA_OK) ∨ fsaSub a b FSA_OK = (0, FSA_ERR_OVERFLOW) := by',
        '  unfold fsaSub FSA_OK',
        '  split <;> simp',
        '',
        'private theorem fsaSub_err_of_ne_any (a b err : Int) (hne : err ≠ FSA_OK) :',
        '    (fsaSub a b err).2 = err := by',
        '  unfold fsaSub FSA_OK at *; split <;> simp_all',
        '',
        'private def evalIOkOrOv (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)',
        '    (e : CExtIExpr) (v : Int) : Prop :=',
        '  evalExtI cfg byteCap m env FSA_OK e = some (v, FSA_OK) ∨',
        '  ∃ v\', evalExtI cfg byteCap m env FSA_OK e = some (v\', FSA_ERR_OVERFLOW)',
        '',
        'private def evalBOkOrOv (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)',
        '    (e : CExtBExpr) (v : Bytes) : Prop :=',
        '  evalExtB cfg byteCap m env FSA_OK e = some (v, FSA_OK) ∨',
        '  ∃ v\', evalExtB cfg byteCap m env FSA_OK e = some (v\', FSA_ERR_OVERFLOW)',
        '',
        'private def evalBListOkOrOv (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)',
        '    (ps : List CExtBExpr) (vs : List Bytes) : Prop :=',
        '  evalExtBList cfg byteCap m env FSA_OK ps = some (vs, FSA_OK) ∨',
        '  ∃ vs\', evalExtBList cfg byteCap m env FSA_OK ps = some (vs\', FSA_ERR_OVERFLOW)',
        '',
        'private def evalPOkOrOv (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)',
        '    (e : CExtIExpr) (p : Bool) : Prop :=',
        '  evalExtI cfg byteCap m env FSA_OK e = some (if p then 1 else 0, FSA_OK) ∨',
        '  ∃ v\', evalExtI cfg byteCap m env FSA_OK e = some (v\', FSA_ERR_OVERFLOW)',
        '',
        'private theorem evalIOkOrOv_of_ok {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {e : CExtIExpr} {v : Int} (h : evalExtI cfg byteCap m env FSA_OK e = some (v, FSA_OK)) :',
        '    evalIOkOrOv cfg byteCap m env e v := Or.inl h',
        '',
        'private theorem evalPOkOrOv_of_ok {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {e : CExtIExpr} {p : Prop} [Decidable p]',
        '    (h : evalExtI cfg byteCap m env FSA_OK e = some (if p then 1 else 0, FSA_OK)) :',
        '    evalPOkOrOv cfg byteCap m env e (decide p) := by',
        '  left; simpa using h',
        '',
        'private theorem evalIOkOrOv_rtAdd {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va)',
        '    (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalIOkOrOv cfg byteCap m env (.rtAdd a b) (va + vb) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · rcases fsaAdd_ok_or_ov va vb with hok | hov',
        '      · left; unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [hok]',
        '      · right; exact ⟨0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [hov]⟩',
        '    · right; refine ⟨(fsaAdd va vb\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '      unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '      exact congrArg (fun e => some ((fsaAdd va vb\' FSA_ERR_OVERFLOW).1, e)) (fsaAdd_err_of_ne_any va vb\' FSA_ERR_OVERFLOW (by decide))',
        '  · rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\'⟩',
        '    right; refine ⟨(fsaAdd va\' vb\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '    unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb\']; dsimp only [Option.bind, Bind.bind]',
        '    exact congrArg (fun e => some ((fsaAdd va\' vb\' FSA_ERR_OVERFLOW).1, e)) (fsaAdd_err_of_ne_any va\' vb\' FSA_ERR_OVERFLOW (by decide))',
        '',
        'private theorem evalIOkOrOv_rtSub {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va)',
        '    (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalIOkOrOv cfg byteCap m env (.rtSub a b) (va - vb) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · rcases fsaSub_ok_or_ov va vb with hok | hov',
        '      · left; unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [hok]',
        '      · right; exact ⟨0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [hov]⟩',
        '    · right; refine ⟨(fsaSub va vb\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '      unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '      exact congrArg (fun e => some ((fsaSub va vb\' FSA_ERR_OVERFLOW).1, e)) (fsaSub_err_of_ne_any va vb\' FSA_ERR_OVERFLOW (by decide))',
        '  · rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\'⟩',
        '    right; refine ⟨(fsaSub va\' vb\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '    unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb\']; dsimp only [Option.bind, Bind.bind]',
        '    exact congrArg (fun e => some ((fsaSub va\' vb\' FSA_ERR_OVERFLOW).1, e)) (fsaSub_err_of_ne_any va\' vb\' FSA_ERR_OVERFLOW (by decide))',
        '',
        'private theorem evalPOkOrOv_ge {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va)',
        '    (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalPOkOrOv cfg byteCap m env (.geE a b) (decide (va ≥ vb)) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · left; unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try simp',
        '    · right; exact ⟨if va ≥ vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try rfl⟩',
        '  · rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\'⟩',
        '    right; exact ⟨if va\' ≥ vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb\']; try rfl⟩',
        '',
        'private theorem evalPOkOrOv_le {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va)',
        '    (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalPOkOrOv cfg byteCap m env (.leE a b) (decide (va ≤ vb)) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · left; unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try simp',
        '    · right; exact ⟨if va ≤ vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try rfl⟩',
        '  · rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\'⟩',
        '    right; exact ⟨if va\' ≤ vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb\']; try rfl⟩',
        '',
        'private theorem evalPOkOrOv_eq {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va)',
        '    (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalPOkOrOv cfg byteCap m env (.eqE a b) (va == vb) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · left; unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try simp',
        '    · right; exact ⟨if va == vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try rfl⟩',
        '  · rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\'⟩',
        '    right; exact ⟨if va\' == vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb\']; try rfl⟩',
        '',
        'private theorem evalPOkOrOv_ne {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va)',
        '    (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalPOkOrOv cfg byteCap m env (.neE a b) (va != vb) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · left; unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try simp',
        '    · right; exact ⟨if va != vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try rfl⟩',
        '  · rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\'⟩',
        '    right; exact ⟨if va\' != vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb\']; try rfl⟩',
        '',
        'private theorem evalPOkOrOv_lt {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va)',
        '    (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalPOkOrOv cfg byteCap m env (.ltE a b) (decide (va < vb)) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · left; unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try simp',
        '    · right; exact ⟨if va < vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try rfl⟩',
        '  · rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\'⟩',
        '    right; exact ⟨if va\' < vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb\']; try rfl⟩',
        '',
        'private theorem evalPOkOrOv_gt {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va)',
        '    (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalPOkOrOv cfg byteCap m env (.gtE a b) (decide (va > vb)) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · left; unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try simp',
        '    · right; exact ⟨if va > vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; try rfl⟩',
        '  · rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\'⟩',
        '    right; exact ⟨if va\' > vb\' then 1 else 0, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb\']; try rfl⟩',
        '',
        'private theorem evalBOkOrOv_of_ok {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {e : CExtBExpr} {v : Bytes} (h : evalExtB cfg byteCap m env FSA_OK e = some (v, FSA_OK)) :',
        '    evalBOkOrOv cfg byteCap m env e v := Or.inl h',
        '',
        'private theorem evalBOkOrOv_rtSlice {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {b : CExtBExpr} {off cnt : CExtIExpr} {vb : Bytes} {vo vc : Int}',
        '    (hb : evalBOkOrOv cfg byteCap m env b vb) (hcap : vb.length ≤ byteCap)',
        '    (ho : evalIOkOrOv cfg byteCap m env off vo) (hc : evalIOkOrOv cfg byteCap m env cnt vc)',
        '    (hoe : ∀ err, err ≠ FSA_OK → ∃ x, evalExtI cfg byteCap m env err off = some (x, err))',
        '    (hce : ∀ err, err ≠ FSA_OK → ∃ x, evalExtI cfg byteCap m env err cnt = some (x, err)) :',
        '    evalBOkOrOv cfg byteCap m env (.rtSlice b off cnt) (byteSlice vb vo vc) := by',
        '  have hne : FSA_ERR_OVERFLOW ≠ FSA_OK := by decide',
        '  have hs_err : ∀ bb oo cc, (fsaSliceSub byteCap bb oo cc FSA_ERR_OVERFLOW).2 = FSA_ERR_OVERFLOW := by',
        '    intro bb oo cc; unfold fsaSliceSub; split <;> (first | simp [hne] | rfl | (split <;> (first | rfl | simp [hne])))',
        '  rcases hb with hb | ⟨vb\', hb⟩',
        '  · rcases ho with ho | ⟨vo\', ho⟩',
        '    · rcases hc with hc | ⟨vc\', hc⟩',
        '      · exact Or.inl (by unfold evalExtB; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hc]; dsimp only [Option.bind, Bind.bind]; rw [fsaSliceSub_eq_byteSlice byteCap vb vo vc hcap])',
        '      · refine Or.inr ⟨(fsaSliceSub byteCap vb vo vc\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '        unfold evalExtB; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '        exact congrArg (fun e => some ((fsaSliceSub byteCap vb vo vc\' FSA_ERR_OVERFLOW).1, e)) (hs_err vb vo vc\')',
        '    · rcases hce FSA_ERR_OVERFLOW hne with ⟨vc\', hc\'⟩',
        '      refine Or.inr ⟨(fsaSliceSub byteCap vb vo\' vc\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '      unfold evalExtB; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hc\']; dsimp only [Option.bind, Bind.bind]',
        '      exact congrArg (fun e => some ((fsaSliceSub byteCap vb vo\' vc\' FSA_ERR_OVERFLOW).1, e)) (hs_err vb vo\' vc\')',
        '  · rcases hoe FSA_ERR_OVERFLOW hne with ⟨vo\', ho\'⟩',
        '    rcases hce FSA_ERR_OVERFLOW hne with ⟨vc\', hc\'⟩',
        '    refine Or.inr ⟨(fsaSliceSub byteCap vb\' vo\' vc\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '    unfold evalExtB; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho\']; dsimp only [Option.bind, Bind.bind]; rw [hc\']; dsimp only [Option.bind, Bind.bind]',
        '    exact congrArg (fun e => some ((fsaSliceSub byteCap vb\' vo\' vc\' FSA_ERR_OVERFLOW).1, e)) (hs_err vb\' vo\' vc\')',
        '',
        'private theorem evalBOkOrOv_pack16 {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {va : Int} (ha : evalIOkOrOv cfg byteCap m env a va) :',
        '    evalBOkOrOv cfg byteCap m env (.pack16 a) (ValueOps.pack16 va) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · exact Or.inl (by unfold evalExtB; rw [ha]; simp [fsaPack16_eq_pack16_all va])',
        '  · exact Or.inr ⟨fsaPack16 va\', by unfold evalExtB; rw [ha]; rfl⟩',
        '',
        'private theorem evalBOkOrOv_pack8 {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {va : Int} (ha : evalIOkOrOv cfg byteCap m env a va) :',
        '    evalBOkOrOv cfg byteCap m env (.pack8 a) (ValueOps.pack8 va) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · exact Or.inl (by unfold evalExtB; rw [ha]; simp [fsaPack8_eq_pack8_all va])',
        '  · exact Or.inr ⟨fsaPack8 va\', by unfold evalExtB; rw [ha]; rfl⟩',
        '',
        'private theorem evalBOkOrOv_pack32 {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {va : Int} (ha : evalIOkOrOv cfg byteCap m env a va) :',
        '    evalBOkOrOv cfg byteCap m env (.pack32 a) (ValueOps.pack32 va) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · exact Or.inl (by unfold evalExtB; rw [ha]; simp [fsaPack32_eq_pack32_all va])',
        '  · exact Or.inr ⟨fsaPack32 va\', by unfold evalExtB; rw [ha]; rfl⟩',
        '',
        'private theorem evalBListOkOrOv_nil {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv} :',
        '    evalBListOkOrOv cfg byteCap m env [] [] := Or.inl rfl',
        '',
        'private theorem evalBListOkOrOv_cons {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {b : CExtBExpr} {rest : List CExtBExpr} {vb : Bytes} {vs : List Bytes}',
        '    (hb : evalBOkOrOv cfg byteCap m env b vb)',
        '    (hr : evalBListOkOrOv cfg byteCap m env rest vs)',
        '    (hre : ∀ err, err ≠ FSA_OK → ∃ x, evalExtBList cfg byteCap m env err rest = some (x, err)) :',
        '    evalBListOkOrOv cfg byteCap m env (b :: rest) (vb :: vs) := by',
        '  have hne : FSA_ERR_OVERFLOW ≠ FSA_OK := by decide',
        '  rcases hb with hb | ⟨vb\', hb⟩',
        '  · rcases hr with hr | ⟨vs\', hr⟩',
        '    · exact Or.inl (by unfold evalExtBList; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [hr])',
        '    · exact Or.inr ⟨vb :: vs\', by unfold evalExtBList; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [hr]⟩',
        '  · rcases hre FSA_ERR_OVERFLOW hne with ⟨vs\', hr\'⟩',
        '    exact Or.inr ⟨vb\' :: vs\', by unfold evalExtBList; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [hr\']⟩',
        '',
        'private theorem fsaAtOrZero_any_bd {cap : Nat} {vb : Bytes} {vo err : Int} :',
        '    (0 : Int) ≤ (fsaAtOrZero cap vb vo err).1 ∧ (fsaAtOrZero cap vb vo err).1 ≤ 255 := by',
        '  unfold fsaAtOrZero; split',
        '  · simp',
        '  · split',
        '    · simp',
        '    · cases hvb : vb[vo.toNat]? with',
        '      | none => simp',
        '      | some b => exact ⟨Int.natCast_nonneg b.val, Int.ofNat_le.mpr (Nat.le_of_lt_succ b.isLt)⟩',
        'private theorem evalExtI_rtAt_ov_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {b : CExtBExpr} {off : CExtIExpr} {v err : Int}',
        '    (h : evalExtI cfg cap m env FSA_OK (.rtAt b off) = some (v, err)) : 0 ≤ v ∧ v ≤ 255 := by',
        '  unfold evalExtI at h',
        '  cases hb : evalExtB cfg cap m env FSA_OK b with',
        '  | none => simp [hb] at h',
        '  | some p =>',
        '    cases ho : evalExtI cfg cap m env p.2 off with',
        '    | none => simp [hb, ho] at h',
        '    | some q =>',
        '      simp [hb, ho] at h',
        '      have hfst : v = (fsaAtOrZero cap p.1 q.1 q.2).1 := (congrArg Prod.fst h).symm',
        '      rw [hfst]; exact fsaAtOrZero_any_bd',
        'private theorem evalExtI_truncU_ov_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {mod : Nat} {a : CExtIExpr} {v err : Int}',
        '    (hm : mod > 0) (h : evalExtI cfg cap m env FSA_OK (.truncU mod a) = some (v, err)) : 0 ≤ v ∧ v ≤ Int.ofNat mod - 1 := by',
        '  unfold evalExtI at h',
        '  cases ha : evalExtI cfg cap m env FSA_OK a with',
        '  | none => simp [ha] at h',
        '  | some p =>',
        '    simp [ha] at h; rw [← h.1]; unfold fsaTruncU',
        '    have hne : mod ≠ 0 := Nat.ne_of_gt hm',
        '    simp only [hne, ↓reduceIte]',
        '    have hp : (0 : Int) < Int.ofNat mod := Int.ofNat_lt.mpr hm',
        '    have hnz : Int.ofNat mod ≠ 0 := by intro h0; rw [h0] at hp; exact Int.lt_irrefl 0 hp',
        '    exact ⟨Int.emod_nonneg p.1 hnz, by have := Int.emod_lt_of_pos p.1 hp; omega⟩',
        'private theorem evalExtI_shrE_ov_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {a : CExtIExpr} {sh : Nat} {ub v err : Int}',
        '    (hinner : ∀ w, evalExtI cfg cap m env FSA_OK a = some (w, err) → 0 ≤ w ∧ w ≤ ub)',
        '    (h : evalExtI cfg cap m env FSA_OK (.shr a sh) = some (v, err)) : 0 ≤ v ∧ v ≤ ub / Int.ofNat (2 ^ sh) := by',
        '  unfold evalExtI at h',
        '  cases ha : evalExtI cfg cap m env FSA_OK a with',
        '  | none => simp [ha] at h',
        '  | some p =>',
        '    simp [ha] at h; rcases h with ⟨rfl, rfl⟩',
        '    have hb := hinner p.1 ha',
        '    unfold fsaShr; simp only [Nat.shiftRight_eq_div_pow]',
        '    have hle_n : p.1.toNat ≤ ub.toNat := by omega',
        '    have hdiv_n : p.1.toNat / 2 ^ sh ≤ ub.toNat / 2 ^ sh := Nat.div_le_div_right hle_n',
        '    have hub_nn : 0 ≤ ub := by omega',
        '    exact ⟨Int.natCast_nonneg _, by simp only [Int.ofNat_eq_natCast] at *; have h := Int.ofNat_le.mpr hdiv_n; rw [Int.natCast_ediv ub.toNat, Int.toNat_of_nonneg hub_nn] at h; exact h⟩',
        'private theorem evalIOkOrOv_mulE_bd {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb lhi rhi : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va) (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (ha_ok : 0 ≤ va ∧ va ≤ lhi) (hb_ok : 0 ≤ vb ∧ vb ≤ rhi)',
        '    (hl : inI64 lhi) (hr : inI64 rhi) (hp : inI64 (lhi * rhi))',
        '    (ha_ov : ∀ v, evalExtI cfg byteCap m env FSA_OK a = some (v, FSA_ERR_OVERFLOW) → 0 ≤ v ∧ v ≤ lhi)',
        '    (hb_ov : ∀ v, evalExtI cfg byteCap m env FSA_OK b = some (v, FSA_ERR_OVERFLOW) → 0 ≤ v ∧ v ≤ rhi)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ x, evalExtI cfg byteCap m env err b = some (x, err) ∧ 0 ≤ x ∧ x ≤ rhi) :',
        '    evalIOkOrOv cfg byteCap m env (.mulE a b) (va * vb) := by',
        '  have h_in : ∀ x y, 0 ≤ x → x ≤ lhi → 0 ≤ y → y ≤ rhi → inI64 x ∧ inI64 y ∧ inI64 (x * y) := by',
        '    intro x y hx0 hxl hy0 hyr; unfold inI64 Int64Min Int64Max at *',
        '    have hxy : x * y ≤ lhi * rhi := Int.mul_le_mul hxl hyr hy0 (by omega)',
        '    have hxy0 : 0 ≤ x * y := Int.mul_nonneg hx0 hy0',
        '    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · have hh := h_in va vb ha_ok.1 ha_ok.2 hb_ok.1 hb_ok.2',
        '      exact Or.inl (by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]; simp [hh])',
        '    · have hvb := hb_ov vb\' hb; have hh := h_in va vb\' ha_ok.1 ha_ok.2 hvb.1 hvb.2',
        '      exact Or.inr ⟨va * vb\', by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]; simp [hh]⟩',
        '  · rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\', hvb0, hvbr⟩',
        '    have hva := ha_ov va\' ha; have hh := h_in va\' vb\' hva.1 hva.2 hvb0 hvbr',
        '    exact Or.inr ⟨va\' * vb\', by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb\']; dsimp only [Option.bind, Bind.bind]; simp [hh]⟩',
        '',
        'private theorem evalIOkOrOv_shrE {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {sh : Nat} {va : Int} (ha : evalIOkOrOv cfg byteCap m env a va) :',
        '    evalIOkOrOv cfg byteCap m env (.shr a sh) (fsaShr va sh) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · exact Or.inl (by unfold evalExtI; rw [ha]; rfl)',
        '  · exact Or.inr ⟨fsaShr va\' sh, by unfold evalExtI; rw [ha]; rfl⟩',
        '',
        'private theorem evalIOkOrOv_truncU {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {mod : Nat} {a : CExtIExpr} {va : Int} (ha : evalIOkOrOv cfg byteCap m env a va) :',
        '    evalIOkOrOv cfg byteCap m env (.truncU mod a) (fsaTruncU mod va) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · exact Or.inl (by unfold evalExtI; rw [ha]; rfl)',
        '  · exact Or.inr ⟨fsaTruncU mod va\', by unfold evalExtI; rw [ha]; rfl⟩',
        '',
        'private theorem evalIOkOrOv_rtAt {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {b : CExtBExpr} {off : CExtIExpr} {vb : Bytes} {vo : Int}',
        '    (hb : evalBOkOrOv cfg byteCap m env b vb) (hcap : vb.length ≤ byteCap)',
        '    (ho : evalIOkOrOv cfg byteCap m env off vo)',
        '    (hoe : ∀ err, err ≠ FSA_OK → ∃ x, evalExtI cfg byteCap m env err off = some (x, err)) :',
        '    evalIOkOrOv cfg byteCap m env (.rtAt b off) (FormalSpecAgent.byteAt vb vo) := by',
        '  have hne : FSA_ERR_OVERFLOW ≠ FSA_OK := by decide',
        '  rcases hb with hb | ⟨vb\', hb⟩',
        '  · rcases ho with ho | ⟨vo\', ho⟩',
        '    · exact Or.inl (by unfold evalExtI; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [fsaAtOrZero_eq_byteAt byteCap vb vo hcap])',
        '    · refine Or.inr ⟨(fsaAtOrZero byteCap vb vo\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '      unfold evalExtI; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]',
        '      exact congrArg (fun e => some ((fsaAtOrZero byteCap vb vo\' FSA_ERR_OVERFLOW).1, e)) (fsaAtOrZero_err_of_ne byteCap vb vo\' FSA_ERR_OVERFLOW hne)',
        '  · rcases hoe FSA_ERR_OVERFLOW hne with ⟨vo\', ho\'⟩',
        '    refine Or.inr ⟨(fsaAtOrZero byteCap vb\' vo\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '    unfold evalExtI; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho\']; dsimp only [Option.bind, Bind.bind]',
        '    exact congrArg (fun e => some ((fsaAtOrZero byteCap vb\' vo\' FSA_ERR_OVERFLOW).1, e)) (fsaAtOrZero_err_of_ne byteCap vb\' vo\' FSA_ERR_OVERFLOW hne)',
        '',
        'private theorem evalIOkOrOv_bytesLen {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {b : CExtBExpr} {vb : Bytes} (hb : evalBOkOrOv cfg byteCap m env b vb) :',
        '    evalIOkOrOv cfg byteCap m env (.bytesLen b) (Int.ofNat vb.length) := by',
        '  rcases hb with hb | ⟨vb\', hb⟩',
        '  · exact Or.inl (by unfold evalExtI; rw [hb]; rfl)',
        '  · exact Or.inr ⟨Int.ofNat vb\'.length, by unfold evalExtI; rw [hb]; rfl⟩',
        '',
        'private theorem evalIOkOrOv_rtCsumv {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {ps : List CExtBExpr} {bss : List Bytes}',
        '    (hp : evalBListOkOrOv cfg byteCap m env ps bss) (hcap : bss.flatten.length ≤ byteCap) :',
        '    evalIOkOrOv cfg byteCap m env (.rtCsumv ps) (ValueOps.checksum bss.flatten) := by',
        '  have hne : FSA_ERR_OVERFLOW ≠ FSA_OK := by decide',
        '  rcases hp with hp | ⟨bss\', hp⟩',
        '  · exact Or.inl (by unfold evalExtI; rw [hp]; dsimp only [Option.bind, Bind.bind]; rw [fsaChecksum16v_ok byteCap bss hcap])',
        '  · refine Or.inr ⟨0, ?_⟩',
        '    unfold evalExtI; rw [hp]; dsimp only [Option.bind, Bind.bind]; unfold fsaChecksum16v; simp [hne]',
        '',
        'private theorem evalBOkOrOv_concatv {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {ps : List CExtBExpr} {bss : List Bytes}',
        '    (hp : evalBListOkOrOv cfg byteCap m env ps bss) (hcap : bss.flatten.length ≤ byteCap) :',
        '    evalBOkOrOv cfg byteCap m env (.rtConcatv ps) bss.flatten := by',
        '  have hne : FSA_ERR_OVERFLOW ≠ FSA_OK := by decide',
        '  rcases hp with hp | ⟨bss\', hp⟩',
        '  · exact Or.inl (by unfold evalExtB; rw [hp]; dsimp only [Option.bind, Bind.bind]; rw [fsaConcatv_ok byteCap bss hcap])',
        '  · refine Or.inr ⟨[], ?_⟩',
        '    unfold evalExtB; rw [hp]; dsimp only [Option.bind, Bind.bind]; unfold fsaConcatv; simp [hne]',
        '',
        'private theorem evalIOkOrOv_rtMul {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va)',
        '    (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalIOkOrOv cfg byteCap m env (.rtMul a b) (va * vb) := by',
        '  have hne : FSA_ERR_OVERFLOW ≠ FSA_OK := by decide',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · by_cases hok : inI64 va ∧ inI64 vb ∧ inI64 (va * vb)',
        '      · exact Or.inl (by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]; unfold fsaMul; split <;> (first | rfl | (exfalso; unfold inI64 Int64Min Int64Max at *; grind)))',
        '      · have hsn : (fsaMul va vb FSA_OK).2 = FSA_ERR_OVERFLOW := by',
        '          unfold fsaMul',
        '          split',
        '          · exact absurd (by assumption) hok',
        '          · simp [FSA_OK]',
        '        refine Or.inr ⟨(fsaMul va vb FSA_OK).1, ?_⟩',
        '        unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '        exact congrArg (fun e => some ((fsaMul va vb FSA_OK).1, e)) hsn',
        '    · have hsn : (fsaMul va vb\' FSA_ERR_OVERFLOW).2 = FSA_ERR_OVERFLOW := by unfold fsaMul; split <;> simp [hne]',
        '      refine Or.inr ⟨(fsaMul va vb\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '      unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '      exact congrArg (fun e => some ((fsaMul va vb\' FSA_ERR_OVERFLOW).1, e)) hsn',
        '  · rcases hbe FSA_ERR_OVERFLOW hne with ⟨vb\', hb⟩',
        '    have hsn : (fsaMul va\' vb\' FSA_ERR_OVERFLOW).2 = FSA_ERR_OVERFLOW := by unfold fsaMul; split <;> simp [hne]',
        '    refine Or.inr ⟨(fsaMul va\' vb\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '    unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '    exact congrArg (fun e => some ((fsaMul va\' vb\' FSA_ERR_OVERFLOW).1, e)) hsn',
        '',
        'private theorem evalIOkOrOv_min {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalIOkOrOv cfg byteCap m env a va)',
        '    (hb : evalIOkOrOv cfg byteCap m env b vb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalIOkOrOv cfg byteCap m env (.minE a b) (min va vb) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · rcases hb with hb | ⟨vb\', hb⟩',
        '    · exact Or.inl (by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]; unfold fsaMin; congr 1; congr 1; rw [Int.min_def]; split <;> omega)',
        '    · exact Or.inr ⟨fsaMin va vb\', by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        '  · rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb⟩',
        '    exact Or.inr ⟨fsaMin va\' vb\', by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        '',
        'private theorem evalIOkOrOv_ite_sc {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {c t e : CExtIExpr} {p : Prop} [Decidable p] {vt ve : Int}',
        '    (hc : evalPOkOrOv cfg byteCap m env c p)',
        '    (ht : p → evalIOkOrOv cfg byteCap m env t vt)',
        '    (he : ¬p → evalIOkOrOv cfg byteCap m env e ve)',
        '    (hte : ∀ err, err ≠ FSA_OK → ∃ x, evalExtI cfg byteCap m env err t = some (x, err))',
        '    (hee : ∀ err, err ≠ FSA_OK → ∃ x, evalExtI cfg byteCap m env err e = some (x, err)) :',
        '    evalIOkOrOv cfg byteCap m env (.iteE c t e) (if p then vt else ve) := by',
        '  rcases hc with hc | ⟨vc, hc⟩',
        '  · by_cases hp : p',
        '    · simp only [hp, ite_true] at hc ⊢',
        '      rcases ht hp with ht_ok | ⟨v\', ht_ov⟩',
        '      · exact Or.inl (by unfold evalExtI; rw [hc]; dsimp only [Option.bind, Bind.bind]; simp [ht_ok])',
        '      · exact Or.inr ⟨v\', by unfold evalExtI; rw [hc]; dsimp only [Option.bind, Bind.bind]; simp [ht_ov]⟩',
        '    · simp only [hp, ite_false] at hc ⊢',
        '      rcases he hp with he_ok | ⟨v\', he_ov⟩',
        '      · exact Or.inl (by unfold evalExtI; rw [hc]; dsimp only [Option.bind, Bind.bind]; simp [he_ok])',
        '      · exact Or.inr ⟨v\', by unfold evalExtI; rw [hc]; dsimp only [Option.bind, Bind.bind]; simp [he_ov]⟩',
        '  · rcases hte FSA_ERR_OVERFLOW (by decide) with ⟨vt\', hte\'⟩',
        '    rcases hee FSA_ERR_OVERFLOW (by decide) with ⟨ve\', hee\'⟩',
        '    by_cases hvc : vc = 0',
        '    · exact Or.inr ⟨ve\', by unfold evalExtI; rw [hc]; dsimp only [Option.bind, Bind.bind]; simp [hvc, hee\']⟩',
        '    · exact Or.inr ⟨vt\', by unfold evalExtI; rw [hc]; dsimp only [Option.bind, Bind.bind]; simp [hvc, hte\']⟩',
        '',
        'private theorem fsaAtOrZero_err_snd {cap : Nat} {vb : Bytes} {vo err : Int} (he : err ≠ FSA_OK) :',
        '    (fsaAtOrZero cap vb vo err).2 = err := by',
        '  unfold fsaAtOrZero; split',
        '  · simp [he]',
        '  · split',
        '    · simp',
        '    · cases vb[vo.toNat]? <;> rfl',
        'private theorem fsaAdd_err_snd_p {a b err : Int} (he : err ≠ FSA_OK) : (fsaAdd a b err).2 = err := by',
        '  have h0 : err ≠ 0 := he',
        '  unfold fsaAdd; split <;> simp [h0]',
        'private theorem fsaReadU16be_err_snd {cap : Nat} {vb : Bytes} {vo err : Int} (he : err ≠ FSA_OK) :',
        '    (fsaReadU16be cap vb vo err).2 = err := by',
        '  unfold fsaReadU16be; dsimp only',
        '  have h0 := fsaAtOrZero_err_snd (cap := cap) (vb := vb) (vo := vo) he',
        '  have h1 := fsaAdd_err_snd_p (a := vo) (b := 1) (err := (fsaAtOrZero cap vb vo err).2) (by rw [h0]; exact he)',
        '  have h2 := fsaAtOrZero_err_snd (cap := cap) (vb := vb) (vo := (fsaAdd vo 1 (fsaAtOrZero cap vb vo err).2).1) (err := (fsaAdd vo 1 (fsaAtOrZero cap vb vo err).2).2) (by rw [h1, h0]; exact he)',
        '  rw [h2, h1, h0]',
        'private theorem evalIOkOrOv_rtU16be_rtSlice {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {b : CExtBExpr} {off cnt rdOff : CExtIExpr} {vb : Bytes} {vo vc vr : Int}',
        '    (hb : evalExtB cfg byteCap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hcap : vb.length ≤ byteCap)',
        '    (ho : evalIOkOrOv cfg byteCap m env off vo)',
        '    (hc : evalIOkOrOv cfg byteCap m env cnt vc)',
        '    (hr : evalExtI cfg byteCap m env FSA_OK rdOff = some (vr, FSA_OK))',
        '    (hsum : inI64 (vr + 1))',
        '    (hce : ∀ err, err ≠ FSA_OK → ∃ x, evalExtI cfg byteCap m env err cnt = some (x, err))',
        '    (hre : ∀ err, err ≠ FSA_OK → ∃ x, evalExtI cfg byteCap m env err rdOff = some (x, err)) :',
        '    evalIOkOrOv cfg byteCap m env (.rtU16be (.rtSlice b off cnt) rdOff) (FormalSpecAgent.byteAt (byteSlice vb vo vc) vr * 256 + FormalSpecAgent.byteAt (byteSlice vb vo vc) (vr + 1)) := by',
        '  have hne : FSA_ERR_OVERFLOW ≠ FSA_OK := by decide',
        '  rcases ho with ho | ⟨vo\', ho⟩',
        '  · rcases hc with hc | ⟨vc\', hc⟩',
        '    · refine Or.inl ?_',
        '      unfold evalExtI evalExtB; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '      rw [fsaSliceSub_eq_byteSlice byteCap vb vo vc hcap]; dsimp only [Option.bind, Bind.bind]; rw [hr]; dsimp only [Option.bind, Bind.bind]',
        '      have hsl : (byteSlice vb vo vc).length ≤ byteCap := by simp only [byteSlice, List.length_take, List.length_drop]; omega',
        '      rw [fsaReadU16be_ok byteCap (byteSlice vb vo vc) vr hsl hsum]',
        '    · rcases hre FSA_ERR_OVERFLOW hne with ⟨vr\', hre\'⟩',
        '      have hs : (fsaSliceSub byteCap vb vo vc\' FSA_ERR_OVERFLOW).2 = FSA_ERR_OVERFLOW := by unfold fsaSliceSub; split <;> (first | simp [hne] | rfl | (split <;> (first | rfl | simp [hne])))',
        '      have h16 := fsaReadU16be_err_snd (cap := byteCap) (vb := (fsaSliceSub byteCap vb vo vc\' FSA_ERR_OVERFLOW).1) (vo := vr\') hne',
        '      refine Or.inr ⟨(fsaReadU16be byteCap (fsaSliceSub byteCap vb vo vc\' FSA_ERR_OVERFLOW).1 vr\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '      unfold evalExtI evalExtB; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '      simp only [hs, hre\', Option.bind, Bind.bind]',
        '      exact congrArg (fun e => some ((fsaReadU16be byteCap (fsaSliceSub byteCap vb vo vc\' FSA_ERR_OVERFLOW).1 vr\' FSA_ERR_OVERFLOW).1, e)) h16',
        '  · rcases hce FSA_ERR_OVERFLOW hne with ⟨vc\', hce\'⟩',
        '    rcases hre FSA_ERR_OVERFLOW hne with ⟨vr\', hre\'⟩',
        '    have hs : (fsaSliceSub byteCap vb vo\' vc\' FSA_ERR_OVERFLOW).2 = FSA_ERR_OVERFLOW := by unfold fsaSliceSub; split <;> (first | simp [hne] | rfl | (split <;> (first | rfl | simp [hne])))',
        '    have h16 := fsaReadU16be_err_snd (cap := byteCap) (vb := (fsaSliceSub byteCap vb vo\' vc\' FSA_ERR_OVERFLOW).1) (vo := vr\') hne',
        '    refine Or.inr ⟨(fsaReadU16be byteCap (fsaSliceSub byteCap vb vo\' vc\' FSA_ERR_OVERFLOW).1 vr\' FSA_ERR_OVERFLOW).1, ?_⟩',
        '    unfold evalExtI evalExtB; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hce\']; dsimp only [Option.bind, Bind.bind]',
        '    simp only [hs, hre\', Option.bind, Bind.bind]',
        '    exact congrArg (fun e => some ((fsaReadU16be byteCap (fsaSliceSub byteCap vb vo\' vc\' FSA_ERR_OVERFLOW).1 vr\' FSA_ERR_OVERFLOW).1, e)) h16',
        '',
        'private theorem evalIOkOrOv_bytesLen_rtSlice {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {b : CExtBExpr} {off cnt : CExtIExpr} {vb : Bytes} {vo vc : Int}',
        '    (hb : evalExtB cfg byteCap m env FSA_OK b = some (vb, FSA_OK))',
        '    (hcap : vb.length ≤ byteCap)',
        '    (ho : evalIOkOrOv cfg byteCap m env off vo)',
        '    (hc : evalIOkOrOv cfg byteCap m env cnt vc)',
        '    (hce : ∀ err, err ≠ FSA_OK → ∃ x, evalExtI cfg byteCap m env err cnt = some (x, err)) :',
        '    evalIOkOrOv cfg byteCap m env (.bytesLen (.rtSlice b off cnt)) (Int.ofNat (byteSlice vb vo vc).length) := by',
        '  have hne : FSA_ERR_OVERFLOW ≠ FSA_OK := by decide',
        '  rcases ho with ho | ⟨vo\', ho⟩',
        '  · rcases hc with hc | ⟨vc\', hc⟩',
        '    · refine Or.inl ?_',
        '      unfold evalExtI evalExtB; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '      rw [fsaSliceSub_eq_byteSlice byteCap vb vo vc hcap]',
        '    · refine Or.inr ⟨Int.ofNat (fsaSliceSub byteCap vb vo vc\' FSA_ERR_OVERFLOW).1.length, ?_⟩',
        '      unfold evalExtI evalExtB; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '      have hs : (fsaSliceSub byteCap vb vo vc\' FSA_ERR_OVERFLOW).2 = FSA_ERR_OVERFLOW := by unfold fsaSliceSub; split <;> (first | simp [hne] | rfl | (split <;> (first | rfl | simp [hne])))',
        '      exact congrArg (fun e => some (Int.ofNat (fsaSliceSub byteCap vb vo vc\' FSA_ERR_OVERFLOW).1.length, e)) hs',
        '  · rcases hce FSA_ERR_OVERFLOW hne with ⟨vc\', hce\'⟩',
        '    refine Or.inr ⟨Int.ofNat (fsaSliceSub byteCap vb vo\' vc\' FSA_ERR_OVERFLOW).1.length, ?_⟩',
        '    unfold evalExtI evalExtB; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hce\']; dsimp only [Option.bind, Bind.bind]',
        '    have hs : (fsaSliceSub byteCap vb vo\' vc\' FSA_ERR_OVERFLOW).2 = FSA_ERR_OVERFLOW := by unfold fsaSliceSub; split <;> (first | simp [hne] | rfl | (split <;> (first | rfl | simp [hne])))',
        '    exact congrArg (fun e => some (Int.ofNat (fsaSliceSub byteCap vb vo\' vc\' FSA_ERR_OVERFLOW).1.length, e)) hs',
        '',
        'private theorem evalPOkOrOv_not {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a : CExtIExpr} {pa : Bool} (ha : evalPOkOrOv cfg byteCap m env a pa) :',
        '    evalPOkOrOv cfg byteCap m env (.notE a) (!pa) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · left; unfold evalExtI; rw [ha]; cases pa <;> simp',
        '  · right; exact ⟨if va\' == 0 then 1 else 0, by unfold evalExtI; rw [ha]; try rfl⟩',
        '',
        'private theorem evalPOkOrOv_and_sc {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {pa pb : Bool}',
        '    (ha : evalPOkOrOv cfg byteCap m env a pa)',
        '    (hb : pa = true → evalPOkOrOv cfg byteCap m env b pb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalPOkOrOv cfg byteCap m env (.andE a b) (pa && pb) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · cases pa',
        '    · left; unfold evalExtI; rw [ha]; simp',
        '    · rcases hb rfl with hbb | ⟨vb\', hbb⟩',
        '      · left; unfold evalExtI; rw [ha]; cases pb <;> simp [hbb]',
        '      · right; exact ⟨if vb\' != 0 then 1 else 0, by unfold evalExtI; rw [ha]; simp [hbb]⟩',
        '  · by_cases hz : (va\' == 0) = true',
        '    · have hz\' : va\' = 0 := by simpa using hz',
        '      right; exact ⟨0, by unfold evalExtI; rw [ha]; simp [hz\']⟩',
        '    · have hz\' : ¬ va\' = 0 := by simpa using hz',
        '      rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\'⟩',
        '      right; exact ⟨if vb\' != 0 then 1 else 0, by unfold evalExtI; rw [ha]; simp [hz\', hb\']⟩',
        '',
        'private theorem evalPOkOrOv_or_sc {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {pa pb : Bool}',
        '    (ha : evalPOkOrOv cfg byteCap m env a pa)',
        '    (hb : pa = false → evalPOkOrOv cfg byteCap m env b pb)',
        '    (hbe : ∀ err, err ≠ FSA_OK → ∃ vb\', evalExtI cfg byteCap m env err b = some (vb\', err)) :',
        '    evalPOkOrOv cfg byteCap m env (.orE a b) (pa || pb) := by',
        '  rcases ha with ha | ⟨va\', ha⟩',
        '  · cases pa',
        '    · rcases hb rfl with hbb | ⟨vb\', hbb⟩',
        '      · left; unfold evalExtI; rw [ha]; cases pb <;> simp [hbb]',
        '      · right; exact ⟨if vb\' != 0 then 1 else 0, by unfold evalExtI; rw [ha]; simp [hbb]⟩',
        '    · left; unfold evalExtI; rw [ha]; simp',
        '  · by_cases hz : (va\' != 0) = true',
        '    · have hz\' : ¬ va\' = 0 := by simpa using hz',
        '      right; exact ⟨1, by unfold evalExtI; rw [ha]; simp [hz\']⟩',
        '    · have hz\' : va\' = 0 := by simpa using hz',
        '      rcases hbe FSA_ERR_OVERFLOW (by decide) with ⟨vb\', hb\'⟩',
        '      right; exact ⟨if vb\' != 0 then 1 else 0, by unfold evalExtI; rw [ha]; simp [hz\', hb\']⟩',
        '',
        'private theorem evalPOkOrOv_memo {cfg : CExtRuntimeCfg} {byteCap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    (slot : Nat) {a : CExtIExpr} {pa : Bool}',
        '    (ha : evalPOkOrOv cfg byteCap m env a pa) :',
        '    evalPOkOrOv cfg byteCap m env (.memoI slot a) pa := ha',
        '',
        'private theorem evalExtGuard_ok_or_ov_of_bool (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)',
        '    (gidx : Nat) (e : CExtIExpr) (p : Bool)',
        '    (hdef : cm.guards[gidx]? = some e)',
        '    (he : evalPOkOrOv cfg cm.byteCap m env e p) :',
        '    evalExtGuard cfg cm m env FSA_OK gidx = some (p, FSA_OK) ∨',
        '    ∃ b\', evalExtGuard cfg cm m env FSA_OK gidx = some (b\', FSA_ERR_OVERFLOW) := by',
        '  rcases he with hok | ⟨v\', hov⟩',
        '  · left; unfold evalExtGuard; rw [hdef]; dsimp only; rw [hok]; cases p <;> simp',
        '  · right; exact ⟨v\' != 0, by unfold evalExtGuard; rw [hdef]; dsimp only; rw [hov]; rfl⟩',
        '',
        'private theorem evalExtBucketAux_cons_err (cfg : CExtRuntimeCfg) (cm : CExtModule)',
        '    (m : CExtMachine) (env : CExtEnv) (r : Nat) (rest : List Nat) (mi cnt err : Int) (hne : err ≠ FSA_OK)',
        '    (hg : ∃ b, evalExtGuard cfg cm m env FSA_OK (cm.ruleGidx.getD r 0) = some (b, err))',
        '    (hrest : ∀ mi\' cnt\', ∃ m2 c2 e2, evalExtBucketAux cfg cm m env err rest mi\' cnt\' = some (m2, c2, e2)) :',
        '    ∃ m2 c2, evalExtBucketAux cfg cm m env FSA_OK (r :: rest) mi cnt = some (m2, c2, err) := by',
        '  rcases hg with ⟨b, hb⟩',
        '  by_cases hbt : b = true',
        '  · subst hbt',
        '    by_cases hcc : cfg.checkConflicts = true',
        '    · rcases hrest (Int.ofNat r) (cnt + 1) with ⟨m2, c2, e2, hr⟩',
        '      have he2 : e2 = err := evalExtBucketAux_preserves_err cfg cm m env err hne rest (Int.ofNat r) (cnt + 1) hr',
        '      exact ⟨m2, c2, by (conv => lhs; unfold evalExtBucketAux; dsimp only); rw [hb]; simp only [Option.bind, Bind.bind, hcc, ↓reduceIte]; exact he2 ▸ hr⟩',
        '    · exact ⟨Int.ofNat r, cnt, by (conv => lhs; unfold evalExtBucketAux; dsimp only); rw [hb]; simp [hcc]⟩',
        '  · rcases hrest mi cnt with ⟨m2, c2, e2, hr⟩',
        '    have he2 : e2 = err := evalExtBucketAux_preserves_err cfg cm m env err hne rest mi cnt hr',
        '    exact ⟨m2, c2, by (conv => lhs; unfold evalExtBucketAux; dsimp only); rw [hb]; simp only [Option.bind, Bind.bind, hbt, Bool.false_eq_true, ↓reduceIte]; exact he2 ▸ hr⟩',
        '',
        'private theorem evalExtI_rtAdd_err_any {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (hne : err ≠ FSA_OK)',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err))',
        '    (hb : ∃ v, evalExtI cfg cap m env err b = some (v, err)) :',
        '    ∃ v, evalExtI cfg cap m env err (.rtAdd a b) = some (v, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  refine ⟨(fsaAdd va vb err).1, ?_⟩',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '  exact congrArg (fun e => some ((fsaAdd va vb err).1, e)) (fsaAdd_err_of_ne_any va vb err hne)',
        '',
        'private theorem evalExtI_rtSub_err_any {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (hne : err ≠ FSA_OK)',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err))',
        '    (hb : ∃ v, evalExtI cfg cap m env err b = some (v, err)) :',
        '    ∃ v, evalExtI cfg cap m env err (.rtSub a b) = some (v, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  refine ⟨(fsaSub va vb err).1, ?_⟩',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]',
        '  exact congrArg (fun e => some ((fsaSub va vb err).1, e)) (fsaSub_err_of_ne_any va vb err hne)',
        '',
        'private theorem evalExtGuard_err_of_i {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv} {err : Int} (gidx : Nat) (e : CExtIExpr)',
        '    (hdef : cm.guards[gidx]? = some e)',
        '    (he : ∃ v, evalExtI cfg cm.byteCap m env err e = some (v, err)) :',
        '    ∃ b, evalExtGuard cfg cm m env err gidx = some (b, err) := by',
        '  rcases he with ⟨v, hv⟩; exact ⟨v != 0, by unfold evalExtGuard; rw [hdef]; dsimp only; rw [hv]; rfl⟩',
        '',
        'private theorem evalExtBucketAux_nil_err (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv) (err : Int) (mi cnt : Int) :',
        '    ∃ m2 c2 e2, evalExtBucketAux cfg cm m env err [] mi cnt = some (m2, c2, e2) := ⟨mi, cnt, err, rfl⟩',
        '',
        'private theorem evalExtBucketAux_cons_ex (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv) (err : Int) (r : Nat) (rest : List Nat) (mi cnt : Int)',
        '    (hg : ∃ b, evalExtGuard cfg cm m env err (cm.ruleGidx.getD r 0) = some (b, err))',
        '    (hrest : ∀ mi\' cnt\', ∃ m2 c2 e2, evalExtBucketAux cfg cm m env err rest mi\' cnt\' = some (m2, c2, e2)) :',
        '    ∃ m2 c2 e2, evalExtBucketAux cfg cm m env err (r :: rest) mi cnt = some (m2, c2, e2) := by',
        '  rcases hg with ⟨b, hb⟩',
        '  by_cases hbt : b = true',
        '  · subst hbt',
        '    by_cases hcc : cfg.checkConflicts = true',
        '    · rcases hrest (Int.ofNat r) (cnt + 1) with ⟨m2, c2, e2, hr⟩',
        '      exact ⟨m2, c2, e2, by (conv => lhs; unfold evalExtBucketAux; dsimp only); rw [hb]; simp only [Option.bind, Bind.bind, hcc, ↓reduceIte]; exact hr⟩',
        '    · exact ⟨Int.ofNat r, cnt, err, by (conv => lhs; unfold evalExtBucketAux; dsimp only); rw [hb]; simp [hcc]⟩',
        '  · rcases hrest mi cnt with ⟨m2, c2, e2, hr⟩',
        '    exact ⟨m2, c2, e2, by (conv => lhs; unfold evalExtBucketAux; dsimp only); rw [hb]; simp only [Option.bind, Bind.bind, hbt, Bool.false_eq_true, ↓reduceIte]; exact hr⟩',
        '',
        'private theorem evalExtStmts_letInt_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {id : Nat} {rhs : CExtIExpr} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : ∃ v, evalExtI cfg cm.byteCap m env err rhs = some (v, err))',
        '    (hcont : ∀ v, ∃ m1 em1 e1, evalExtStmts cfg cm m (setLocInt env id v) emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.letInt id rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hr with ⟨v, hv⟩; unfold evalExtStmts; rw [hv]; dsimp only [Option.bind, Bind.bind]; exact hcont v',
        '',
        'private theorem evalExtStmts_letInt_nn_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {id : Nat} {rhs : CExtIExpr} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : ∃ v, evalExtI cfg cm.byteCap m env err rhs = some (v, err) ∧ 0 ≤ v)',
        '    (hcont : ∀ v, 0 ≤ v → ∃ m1 em1 e1, evalExtStmts cfg cm m (setLocInt env id v) emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.letInt id rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hr with ⟨v, hv, hnn⟩; unfold evalExtStmts; rw [hv]; dsimp only [Option.bind, Bind.bind]; exact hcont v hnn',
        '',
        'private theorem evalExtStmts_letInt_bd_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {id : Nat} {rhs : CExtIExpr} {rest : List CExtStmt} {lo hi : Int}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : ∃ v, evalExtI cfg cm.byteCap m env err rhs = some (v, err) ∧ lo ≤ v ∧ v ≤ hi)',
        '    (hcont : ∀ v, lo ≤ v → v ≤ hi → ∃ m1 em1 e1, evalExtStmts cfg cm m (setLocInt env id v) emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.letInt id rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hr with ⟨v, hv, hlo, hhi⟩; unfold evalExtStmts; rw [hv]; dsimp only [Option.bind, Bind.bind]; exact hcont v hlo hhi',
        '',
        'private theorem evalExtStmts_letBytes_bd_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {id : Nat} {rhs : CExtBExpr} {rest : List CExtStmt} {hi : Nat}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : ∃ bs, evalExtB cfg cm.byteCap m env err rhs = some (bs, err) ∧ bs.length ≤ hi)',
        '    (hcont : ∀ bs, bs.length ≤ hi → ∃ m1 em1 e1, evalExtStmts cfg cm m (setLocBytes env id bs) emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.letBytes id rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hr with ⟨bs, hbs, hhi⟩; unfold evalExtStmts; rw [hbs]; dsimp only [Option.bind, Bind.bind]; exact hcont bs hhi',
        '',
        'private theorem evalExtPackList_nil_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} :',
        '    ∃ x, evalExtPackList cfg cap m env err [] = some (x, err) := ⟨[], rfl⟩',
        '',
        'private theorem evalExtPackList_cons_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int}',
        '    {ei : CExtIExpr} {sh : Nat} {rest : List (CExtIExpr × Nat)}',
        '    (he : ∃ v, evalExtI cfg cap m env err ei = some (v, err))',
        '    (htl : ∃ tl, evalExtPackList cfg cap m env err rest = some (tl, err)) :',
        '    ∃ x, evalExtPackList cfg cap m env err ((ei, sh) :: rest) = some (x, err) := by',
        '  rcases he with ⟨v, hv⟩; rcases htl with ⟨tl, ht⟩',
        '  exact ⟨fsaByteExtract v sh :: tl, by unfold evalExtPackList; rw [hv]; simp [Option.bind, ht]⟩',
        '',
        'private theorem evalExtB_packParts_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int}',
        '    {elems : List (CExtIExpr × Nat)}',
        '    (hp : ∃ bs, evalExtPackList cfg cap m env err elems = some (bs, err)) :',
        '    ∃ x, evalExtB cfg cap m env err (.packParts elems) = some (x, err) := hp',
        '',
        'private theorem evalExtB_pack8_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr}',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err) ∧ 0 ≤ v) :',
        '    ∃ x, evalExtB cfg cap m env err (.pack8 a) = some (x, err) := by',
        '  rcases ha with ⟨v, hv, _⟩; exact ⟨fsaPack8 v, by simp [evalExtB, hv]⟩',
        'private theorem evalExtB_pack16_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr}',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err) ∧ 0 ≤ v) :',
        '    ∃ x, evalExtB cfg cap m env err (.pack16 a) = some (x, err) := by',
        '  rcases ha with ⟨v, hv, _⟩; exact ⟨fsaPack16 v, by simp [evalExtB, hv]⟩',
        'private theorem evalExtB_pack32_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr}',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err) ∧ 0 ≤ v) :',
        '    ∃ x, evalExtB cfg cap m env err (.pack32 a) = some (x, err) := by',
        '  rcases ha with ⟨v, hv, _⟩; exact ⟨fsaPack32 v, by simp [evalExtB, hv]⟩',
        '',
        'private theorem evalExtI_err_nn_of_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {e : CExtIExpr}',
        '    (he : ∃ v, evalExtI cfg cap m env err e = some (v, err))',
        '    (hnn : ∀ v, evalExtI cfg cap m env err e = some (v, err) → 0 ≤ v) :',
        '    ∃ v, evalExtI cfg cap m env err e = some (v, err) ∧ 0 ≤ v := by',
        '  rcases he with ⟨v, hv⟩; exact ⟨v, hv, hnn v hv⟩',
        '',
        'private theorem evalExtI_locInt_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (id : Nat)',
        '    (hnn : 0 ≤ env.locInt id) :',
        '    ∃ v, evalExtI cfg cap m env err (.locInt id) = some (v, err) ∧ 0 ≤ v := ⟨env.locInt id, rfl, hnn⟩',
        'private theorem evalExtI_svar_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sl : Nat)',
        '    (hnn : 0 ≤ m.svars sl) :',
        '    ∃ v, evalExtI cfg cap m env err (.stateVar sl) = some (v, err) ∧ 0 ≤ v := ⟨m.svars sl, rfl, hnn⟩',
        'private theorem evalExtI_evInt_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sl : Nat)',
        '    (hnn : 0 ≤ env.evInt sl) :',
        '    ∃ v, evalExtI cfg cap m env err (.evInt sl) = some (v, err) ∧ 0 ≤ v := ⟨env.evInt sl, rfl, hnn⟩',
        'private theorem evalExtI_lit_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (v : Int)',
        '    (hnn : 0 ≤ v) :',
        '    ∃ x, evalExtI cfg cap m env err (.litInt v) = some (x, err) ∧ 0 ≤ x := ⟨v, rfl, hnn⟩',
        'private theorem evalExtI_bytesLen_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {b : CExtBExpr}',
        '    (hb : ∃ x, evalExtB cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.bytesLen b) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases hb with ⟨bs, h⟩; exact ⟨Int.ofNat bs.length, by unfold evalExtI; rw [h]; rfl, Int.natCast_nonneg _⟩',
        'private theorem evalExtI_rtCsum_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtB cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtCsum a) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨ba, ha⟩',
        '  refine ⟨(fsaChecksum16v cap [ba] err).1, ?_, ?_⟩',
        '  · unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaChecksum16v_err_of_ne cap [ba] err he))',
        '  · unfold fsaChecksum16v; simp [he]',
        'private theorem evalExtI_rtCsumv_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {ps : List CExtBExpr}',
        '    (he : err ≠ FSA_OK) (hp : ∃ x, evalExtBList cfg cap m env err ps = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtCsumv ps) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases hp with ⟨bss, hp⟩',
        '  refine ⟨(fsaChecksum16v cap bss err).1, ?_, ?_⟩',
        '  · unfold evalExtI; rw [hp]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaChecksum16v_err_of_ne cap bss err he))',
        '  · unfold fsaChecksum16v; simp [he]',
        'private theorem evalExtI_rtAt_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr} {off : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtB cfg cap m env err a = some (x, err)) (ho : ∃ x, evalExtI cfg cap m env err off = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtAt a off) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨ba, ha⟩; rcases ho with ⟨vo, ho⟩',
        '  refine ⟨(fsaAtOrZero cap ba vo err).1, ?_, ?_⟩',
        '  · unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaAtOrZero_err_of_ne cap ba vo err he))',
        '  · unfold fsaAtOrZero; split <;> (try exact Int.le_refl _); split <;> (try exact Int.le_refl _); cases ba[vo.toNat]? <;> exact Int.natCast_nonneg _',
        'private theorem fsaAtOrZero_fst_nonneg (cap : Nat) (a : Bytes) (off err : Int) : 0 ≤ (fsaAtOrZero cap a off err).1 := by',
        '  unfold fsaAtOrZero; split',
        '  · exact Int.le_refl _',
        '  · split',
        '    · exact Int.le_refl _',
        '    · cases a[off.toNat]? <;> exact Int.natCast_nonneg _',
        'private theorem evalExtI_truncU_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (mod_ : Nat) {a : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.truncU mod_ a) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha⟩',
        '  refine ⟨fsaTruncU mod_ va, by unfold evalExtI; rw [ha]; rfl, ?_⟩',
        '  unfold fsaTruncU; by_cases hm : mod_ = 0',
        '  · simp [hm]',
        '  · simp only [hm, ↓reduceIte]; exact Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hm)',
        'private theorem evalExtI_shr_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sh : Nat) {a : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.shr a sh) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha⟩; exact ⟨fsaShr va sh, by unfold evalExtI; rw [ha]; rfl, Int.natCast_nonneg _⟩',
        'private theorem evalExtI_shl_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sh : Nat) {a : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.shl a sh) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha⟩; exact ⟨fsaShl va sh, by unfold evalExtI; rw [ha]; rfl, Int.natCast_nonneg _⟩',
        'private theorem evalExtI_bitAndU32_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.bitAndU32 a b) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩; exact ⟨fsaBitAndU32 va vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb], Int.natCast_nonneg _⟩',
        'private theorem evalExtI_bitAndU64_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.bitAndU64 a b) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩; exact ⟨fsaBitAndU64 va vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb], Int.natCast_nonneg _⟩',
        'private theorem evalExtI_bitOr_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.bitOr a b) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩; exact ⟨fsaBitOr va vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb], Int.natCast_nonneg _⟩',
        'private theorem evalExtI_rtAdd_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err) ∧ 0 ≤ x) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err) ∧ 0 ≤ x) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtAdd a b) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha, hna⟩; rcases hb with ⟨vb, hb, hnb⟩',
        '  refine ⟨(fsaAdd va vb err).1, ?_, ?_⟩',
        '  · unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaAdd_err_of_ne va vb err he))',
        '  · unfold fsaAdd; split <;> omega',
        'private theorem evalExtI_rtMul_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err) ∧ 0 ≤ x) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err) ∧ 0 ≤ x) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtMul a b) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha, hna⟩; rcases hb with ⟨vb, hb, hnb⟩',
        '  refine ⟨(fsaMul va vb err).1, ?_, ?_⟩',
        '  · unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaMul_err_of_ne va vb err he))',
        '  · unfold fsaMul; split',
        '    · exact Int.mul_nonneg hna hnb',
        '    · exact Int.le_refl _',
        'private theorem evalExtI_rtU16be_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr} {off : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtB cfg cap m env err a = some (x, err)) (ho : ∃ x, evalExtI cfg cap m env err off = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtU16be a off) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨ba, ha⟩; rcases ho with ⟨vo, ho⟩',
        '  refine ⟨(fsaReadU16be cap ba vo err).1, ?_, ?_⟩',
        '  · unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaReadU16be_err_of_ne cap ba vo err he))',
        '  · unfold fsaReadU16be; dsimp only',
        '    have h0 := fsaAtOrZero_fst_nonneg cap ba vo err',
        '    have h1 := fsaAtOrZero_fst_nonneg cap ba (fsaAdd vo 1 (fsaAtOrZero cap ba vo err).snd).1 (fsaAdd vo 1 (fsaAtOrZero cap ba vo err).snd).snd',
        '    omega',
        'private theorem evalExtI_rtU32be_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr} {off : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtB cfg cap m env err a = some (x, err)) (ho : ∃ x, evalExtI cfg cap m env err off = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtU32be a off) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨ba, ha⟩; rcases ho with ⟨vo, ho⟩',
        '  refine ⟨(fsaReadU32be cap ba vo err).1, ?_, ?_⟩',
        '  · unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaReadU32be_err_of_ne cap ba vo err he))',
        '  · have h16 : ∀ o, 0 ≤ (fsaReadU16be cap ba o err).1 := fun o => by',
        '      unfold fsaReadU16be; dsimp only',
        '      have h0 := fsaAtOrZero_fst_nonneg cap ba o err',
        '      have h1 := fsaAtOrZero_fst_nonneg cap ba (fsaAdd o 1 (fsaAtOrZero cap ba o err).snd).1 (fsaAdd o 1 (fsaAtOrZero cap ba o err).snd).snd',
        '      omega',
        '    have h16e : ∀ o e, 0 ≤ (fsaReadU16be cap ba o e).1 := fun o e => by',
        '      unfold fsaReadU16be; dsimp only',
        '      have h0 := fsaAtOrZero_fst_nonneg cap ba o e',
        '      have h1 := fsaAtOrZero_fst_nonneg cap ba (fsaAdd o 1 (fsaAtOrZero cap ba o e).snd).1 (fsaAdd o 1 (fsaAtOrZero cap ba o e).snd).snd',
        '      omega',
        '    unfold fsaReadU32be; dsimp only',
        '    have h0 := h16e vo err',
        '    have h1 := h16e (fsaAdd vo 2 (fsaReadU16be cap ba vo err).snd).1 (fsaAdd vo 2 (fsaReadU16be cap ba vo err).snd).snd',
        '    omega',
        'private theorem evalExtI_seqAdd_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.seqAdd a b) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨fsaSeqAdd va vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb], Int.emod_nonneg _ (by decide)⟩',
        'private theorem evalExtI_seqDist_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.seqDist a b) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨fsaSeqDist va vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb], Int.emod_nonneg _ (by decide)⟩',
        'private theorem evalExtI_iteE_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {c t f : CExtIExpr}',
        '    (hc : ∃ x, evalExtI cfg cap m env err c = some (x, err))',
        '    (ht : ∃ x, evalExtI cfg cap m env err t = some (x, err) ∧ 0 ≤ x)',
        '    (hf : ∃ x, evalExtI cfg cap m env err f = some (x, err) ∧ 0 ≤ x) :',
        '    ∃ x, evalExtI cfg cap m env err (.iteE c t f) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases hc with ⟨vc, hc⟩; unfold evalExtI; rw [hc]; dsimp only [Option.bind, Bind.bind]; split <;> assumption',
        'private theorem evalExtI_min_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err) ∧ 0 ≤ x)',
        '    (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err) ∧ 0 ≤ x) :',
        '    ∃ x, evalExtI cfg cap m env err (.minE a b) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha, hna⟩; rcases hb with ⟨vb, hb, hnb⟩',
        '  exact ⟨fsaMin va vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb], by unfold fsaMin; split <;> omega⟩',
        'private theorem evalExtI_rtAddCert_strict_err_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (hs : cfg.strictArith = true) (he : err ≠ FSA_OK)',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err) ∧ 0 ≤ x) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err) ∧ 0 ≤ x) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtAddCert a b) = some (x, err) ∧ 0 ≤ x := by',
        '  rcases ha with ⟨va, ha, hna⟩; rcases hb with ⟨vb, hb, hnb⟩',
        '  refine ⟨(fsaAdd va vb err).1, ?_, ?_⟩',
        '  · unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp only [Option.bind, Bind.bind, hs, ↓reduceIte]; exact congrArg some (Prod.ext rfl (fsaAdd_err_of_ne va vb err he))',
        '  · unfold fsaAdd; split <;> omega',
        '',
        'private theorem evalExtStmts_letBytes_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {id : Nat} {rhs : CExtBExpr} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop}',
        '    (hr : ∃ bs, evalExtB cfg cm.byteCap m env err rhs = some (bs, err))',
        '    (hcont : ∀ bs, ∃ m1 em1 e1, evalExtStmts cfg cm m (setLocBytes env id bs) emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.letBytes id rhs :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hr with ⟨bs, hb⟩; unfold evalExtStmts; rw [hb]; dsimp only [Option.bind, Bind.bind]; exact hcont bs',
        '',
        'private theorem evalExtStmts_armTimer_err_ex {cfg : CExtRuntimeCfg} {cm : CExtModule} {m : CExtMachine} {env : CExtEnv}',
        '    {emits : List CEmit} {err : Int} {ti : Nat} {delay : CExtIExpr} {rest : List CExtStmt}',
        '    {Q : CExtMachine → List CEmit → Int → Prop} (he : err ≠ FSA_OK)',
        '    (hd : ∃ v, evalExtI cfg cm.byteCap m env err delay = some (v, err))',
        '    (hcont : ∃ m1 em1 e1, evalExtStmts cfg cm (setExtTimer m ti (m.active ti) (m.due ti)) env emits err rest = some (m1, em1, e1) ∧ Q m1 em1 e1) :',
        '    ∃ m1 em1 e1, evalExtStmts cfg cm m env emits err (.armTimer ti delay :: rest) = some (m1, em1, e1) ∧ Q m1 em1 e1 := by',
        '  rcases hd with ⟨vd, hv⟩; unfold evalExtStmts; rw [hv]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaArmTimerVal_err_of_ne _ _ _ _ _ he]; exact hcont',
        '',
        'private theorem evalExtI_err_of_ok_skip : True := trivial',
        'private theorem evalExtI_lit_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (v : Int) :',
        '    ∃ x, evalExtI cfg cap m env err (.litInt v) = some (x, err) := ⟨v, rfl⟩',
        'private theorem evalExtI_svar_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sl : Nat) :',
        '    ∃ x, evalExtI cfg cap m env err (.stateVar sl) = some (x, err) := ⟨m.svars sl, rfl⟩',
        'private theorem evalExtI_evInt_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sl : Nat) :',
        '    ∃ x, evalExtI cfg cap m env err (.evInt sl) = some (x, err) := ⟨env.evInt sl, rfl⟩',
        'private theorem evalExtI_locInt_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (id : Nat) :',
        '    ∃ x, evalExtI cfg cap m env err (.locInt id) = some (x, err) := ⟨env.locInt id, rfl⟩',
        'private theorem evalExtB_lit_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (bs : Bytes) :',
        '    ∃ x, evalExtB cfg cap m env err (.litBytes bs) = some (x, err) := ⟨bs, rfl⟩',
        'private theorem evalExtB_bvar_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sl : Nat) :',
        '    ∃ x, evalExtB cfg cap m env err (.bvar sl) = some (x, err) := ⟨m.bvars sl, rfl⟩',
        'private theorem evalExtB_evBytes_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sl : Nat) :',
        '    ∃ x, evalExtB cfg cap m env err (.evBytes sl) = some (x, err) := ⟨env.evBytes sl, rfl⟩',
        'private theorem evalExtB_locBytes_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (id : Nat) :',
        '    ∃ x, evalExtB cfg cap m env err (.locBytes id) = some (x, err) := ⟨env.locBytes id, rfl⟩',
        'private theorem evalExtI_bytesLen_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {b : CExtBExpr}',
        '    (hb : ∃ x, evalExtB cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.bytesLen b) = some (x, err) := by',
        '  rcases hb with ⟨bs, h⟩; exact ⟨_, by unfold evalExtI; rw [h]; rfl⟩',
        'private theorem evalExtI_rtAdd_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtAdd a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨(fsaAdd va vb err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaAdd_err_of_ne va vb err he))⟩',
        'private theorem evalExtI_rtSub_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtSub a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨(fsaSub va vb err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaSub_err_of_ne va vb err he))⟩',
        'private theorem evalExtI_rtMul_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtMul a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨(fsaMul va vb err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaMul_err_of_ne va vb err he))⟩',
        'private theorem evalExtI_rtAt_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr} {off : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtB cfg cap m env err a = some (x, err)) (ho : ∃ x, evalExtI cfg cap m env err off = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtAt a off) = some (x, err) := by',
        '  rcases ha with ⟨ba, ha⟩; rcases ho with ⟨vo, ho⟩',
        '  exact ⟨(fsaAtOrZero cap ba vo err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaAtOrZero_err_of_ne cap ba vo err he))⟩',
        'private theorem evalExtI_rtU16be_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr} {off : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtB cfg cap m env err a = some (x, err)) (ho : ∃ x, evalExtI cfg cap m env err off = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtU16be a off) = some (x, err) := by',
        '  rcases ha with ⟨ba, ha⟩; rcases ho with ⟨vo, ho⟩',
        '  exact ⟨(fsaReadU16be cap ba vo err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaReadU16be_err_of_ne cap ba vo err he))⟩',
        'private theorem evalExtI_rtU32be_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr} {off : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtB cfg cap m env err a = some (x, err)) (ho : ∃ x, evalExtI cfg cap m env err off = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtU32be a off) = some (x, err) := by',
        '  rcases ha with ⟨ba, ha⟩; rcases ho with ⟨vo, ho⟩',
        '  exact ⟨(fsaReadU32be cap ba vo err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaReadU32be_err_of_ne cap ba vo err he))⟩',
        'private theorem evalExtI_rtLenCap_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtLenCap a) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩',
        '  exact ⟨(fsaLenCap cap va err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaLenCap_err_of_ne cap va err he))⟩',
        'private theorem evalExtI_rtCsum_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtB cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtCsum a) = some (x, err) := by',
        '  rcases ha with ⟨ba, ha⟩',
        '  exact ⟨(fsaChecksum16v cap [ba] err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaChecksum16v_err_of_ne cap [ba] err he))⟩',
        'private theorem evalExtBList_nil_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} :',
        '    ∃ x, evalExtBList cfg cap m env err [] = some (x, err) := ⟨[], rfl⟩',
        'private theorem evalExtBList_cons_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {b : CExtBExpr} {rest : List CExtBExpr}',
        '    (hb : ∃ x, evalExtB cfg cap m env err b = some (x, err)) (hr : ∃ x, evalExtBList cfg cap m env err rest = some (x, err)) :',
        '    ∃ x, evalExtBList cfg cap m env err (b :: rest) = some (x, err) := by',
        '  rcases hb with ⟨bh, hb⟩; rcases hr with ⟨bt, hr⟩',
        '  exact ⟨bh :: bt, by unfold evalExtBList; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [hr]⟩',
        'private theorem evalExtI_rtCsumv_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {ps : List CExtBExpr}',
        '    (he : err ≠ FSA_OK) (hp : ∃ x, evalExtBList cfg cap m env err ps = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtCsumv ps) = some (x, err) := by',
        '  rcases hp with ⟨bss, hp⟩',
        '  exact ⟨(fsaChecksum16v cap bss err).1, by unfold evalExtI; rw [hp]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaChecksum16v_err_of_ne cap bss err he))⟩',
        'private theorem evalExtB_concatv_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {ps : List CExtBExpr}',
        '    (he : err ≠ FSA_OK) (hp : ∃ x, evalExtBList cfg cap m env err ps = some (x, err)) :',
        '    ∃ x, evalExtB cfg cap m env err (.rtConcatv ps) = some (x, err) := by',
        '  rcases hp with ⟨bss, hp⟩',
        '  exact ⟨(fsaConcatv cap bss err).1, by unfold evalExtB; rw [hp]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaConcatv_err_of_ne cap bss err he))⟩',
        'private theorem evalExtB_rtSlice_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr} {off cnt : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (ha : ∃ x, evalExtB cfg cap m env err a = some (x, err)) (ho : ∃ x, evalExtI cfg cap m env err off = some (x, err)) (hc : ∃ x, evalExtI cfg cap m env err cnt = some (x, err)) :',
        '    ∃ x, evalExtB cfg cap m env err (.rtSlice a off cnt) = some (x, err) := by',
        '  rcases ha with ⟨ba, ha⟩; rcases ho with ⟨vo, ho⟩; rcases hc with ⟨vc, hc⟩',
        '  exact ⟨(fsaSliceSub cap ba vo vc err).1, by unfold evalExtB; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hc]; dsimp only [Option.bind, Bind.bind]; exact congrArg some (Prod.ext rfl (fsaSliceSub_err_of_ne cap ba vo vc err he))⟩',
        'private theorem evalExtI_min_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.minE a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨fsaMin va vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        'private theorem evalExtI_iteE_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {c t f : CExtIExpr}',
        '    (hc : ∃ x, evalExtI cfg cap m env err c = some (x, err))',
        '    (ht : ∃ x, evalExtI cfg cap m env err t = some (x, err))',
        '    (hf : ∃ x, evalExtI cfg cap m env err f = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.iteE c t f) = some (x, err) := by',
        '  rcases hc with ⟨vc, hc⟩; unfold evalExtI; rw [hc]; dsimp only [Option.bind, Bind.bind]; split <;> assumption',
        'private theorem evalExtB_iteB_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {c : CExtIExpr} {t f : CExtBExpr}',
        '    (hc : ∃ x, evalExtI cfg cap m env err c = some (x, err))',
        '    (ht : ∃ x, evalExtB cfg cap m env err t = some (x, err))',
        '    (hf : ∃ x, evalExtB cfg cap m env err f = some (x, err)) :',
        '    ∃ x, evalExtB cfg cap m env err (.iteB c t f) = some (x, err) := by',
        '  rcases hc with ⟨vc, hc⟩; unfold evalExtB; rw [hc]; dsimp only [Option.bind, Bind.bind]; split <;> assumption',
        'private theorem evalExtI_cmp_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    (∃ x, evalExtI cfg cap m env err (.eqE a b) = some (x, err)) ∧',
        '    (∃ x, evalExtI cfg cap m env err (.neE a b) = some (x, err)) ∧',
        '    (∃ x, evalExtI cfg cap m env err (.ltE a b) = some (x, err)) ∧',
        '    (∃ x, evalExtI cfg cap m env err (.leE a b) = some (x, err)) ∧',
        '    (∃ x, evalExtI cfg cap m env err (.gtE a b) = some (x, err)) ∧',
        '    (∃ x, evalExtI cfg cap m env err (.geE a b) = some (x, err)) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨⟨if va == vb then 1 else 0, by simp [evalExtI, ha, hb, Option.bind, Bind.bind]⟩, ⟨if va != vb then 1 else 0, by simp [evalExtI, ha, hb, Option.bind, Bind.bind]⟩, ⟨if va < vb then 1 else 0, by simp [evalExtI, ha, hb, Option.bind, Bind.bind]⟩, ⟨if va ≤ vb then 1 else 0, by simp [evalExtI, ha, hb, Option.bind, Bind.bind]⟩, ⟨if va > vb then 1 else 0, by simp [evalExtI, ha, hb, Option.bind, Bind.bind]⟩, ⟨if va ≥ vb then 1 else 0, by simp [evalExtI, ha, hb, Option.bind, Bind.bind]⟩⟩',
        'private theorem evalExtI_sliceEq_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtBExpr}',
        '    (ha : ∃ x, evalExtB cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtB cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.sliceEq a b) = some (x, err) := by',
        '  rcases ha with ⟨ba, ha⟩; rcases hb with ⟨bb, hb⟩',
        '  exact ⟨_, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        'private theorem evalExtI_andE_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.andE a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; split',
        '  · exact ⟨0, rfl⟩',
        '  · rw [hb]; exact ⟨_, rfl⟩',
        'private theorem evalExtI_orE_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.orE a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; split',
        '  · exact ⟨1, rfl⟩',
        '  · rw [hb]; exact ⟨_, rfl⟩',
        'private theorem evalExtI_notE_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.notE a) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; exact ⟨_, by unfold evalExtI; rw [ha]; rfl⟩',
        'private theorem evalExtI_addE_err_of_i64 {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    {va vb : Int}',
        '    (ha : evalExtI cfg cap m env err a = some (va, err)) (hb : evalExtI cfg cap m env err b = some (vb, err))',
        '    (h1 : inI64 va) (h2 : inI64 vb) (h3 : inI64 (va + vb)) :',
        '    ∃ x, evalExtI cfg cap m env err (.addE a b) = some (x, err) :=',
        '  ⟨va + vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [h1, h2, h3]⟩',
        'private theorem evalExtI_addE_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    {lo1 hi1 lo2 hi2 : Int}',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err) ∧ lo1 ≤ v ∧ v ≤ hi1)',
        '    (hb : ∃ v, evalExtI cfg cap m env err b = some (v, err) ∧ lo2 ≤ v ∧ v ≤ hi2)',
        '    (h1 : inI64 lo1 ∧ inI64 hi1) (h2 : inI64 lo2 ∧ inI64 hi2) (h3 : inI64 (lo1 + lo2) ∧ inI64 (hi1 + hi2)) :',
        '    ∃ v, evalExtI cfg cap m env err (.addE a b) = some (v, err) ∧ (lo1 + lo2) ≤ v ∧ v ≤ (hi1 + hi2) := by',
        '  rcases ha with ⟨va, ha, hlo1, hhi1⟩; rcases hb with ⟨vb, hb, hlo2, hhi2⟩',
        '  refine ⟨va + vb, ?_, by omega, by omega⟩',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  have : inI64 va ∧ inI64 vb ∧ inI64 (va + vb) := by unfold inI64 Int64Min Int64Max at *; constructor <;> (try constructor) <;> omega',
        '  simp [this]',
        'private theorem fsaAtOrZero_err_bd {cap : Nat} {vb : Bytes} {vo err : Int} (he : err ≠ FSA_OK) :',
        '    (0 : Int) ≤ (fsaAtOrZero cap vb vo err).1 ∧ (fsaAtOrZero cap vb vo err).1 ≤ 255 ∧ (fsaAtOrZero cap vb vo err).2 = err := by',
        '  have h0 : err ≠ 0 := he',
        '  unfold fsaAtOrZero',
        '  split',
        '  · simp [he]',
        '  · split',
        '    · simp',
        '    · cases hvb : vb[vo.toNat]? with',
        '      | none => simp',
        '      | some b => exact ⟨Int.natCast_nonneg b.val, Int.ofNat_le.mpr (Nat.le_of_lt_succ b.isLt), rfl⟩',
        'private theorem fsaAdd_err_snd {a b err : Int} (he : err ≠ FSA_OK) : (fsaAdd a b err).2 = err := by',
        '  have h0 : err ≠ 0 := he',
        '  unfold fsaAdd; split <;> simp [h0]',
        'private theorem fsaReadU16be_err_bd {cap : Nat} {vb : Bytes} {vo err : Int} (he : err ≠ FSA_OK) :',
        '    (0 : Int) ≤ (fsaReadU16be cap vb vo err).1 ∧ (fsaReadU16be cap vb vo err).1 ≤ 65535 ∧ (fsaReadU16be cap vb vo err).2 = err := by',
        '  unfold fsaReadU16be; dsimp only',
        '  have h0 := fsaAtOrZero_err_bd (cap := cap) (vb := vb) (vo := vo) he',
        '  have h1 := fsaAdd_err_snd (a := vo) (b := 1) (err := (fsaAtOrZero cap vb vo err).2) (by rw [h0.2.2]; exact he)',
        '  have h2 := fsaAtOrZero_err_bd (cap := cap) (vb := vb) (vo := (fsaAdd vo 1 (fsaAtOrZero cap vb vo err).2).1) (err := (fsaAdd vo 1 (fsaAtOrZero cap vb vo err).2).2) (by rw [h1, h0.2.2]; exact he)',
        '  exact ⟨by omega, by omega, by rw [h2.2.2, h1, h0.2.2]⟩',
        'private theorem fsaReadU32be_err_bd {cap : Nat} {vb : Bytes} {vo err : Int} (he : err ≠ FSA_OK) :',
        '    (0 : Int) ≤ (fsaReadU32be cap vb vo err).1 ∧ (fsaReadU32be cap vb vo err).1 ≤ 4294967295 ∧ (fsaReadU32be cap vb vo err).2 = err := by',
        '  unfold fsaReadU32be; dsimp only',
        '  have h0 := fsaReadU16be_err_bd (cap := cap) (vb := vb) (vo := vo) he',
        '  have h1 := fsaAdd_err_snd (a := vo) (b := 2) (err := (fsaReadU16be cap vb vo err).2) (by rw [h0.2.2]; exact he)',
        '  have h2 := fsaReadU16be_err_bd (cap := cap) (vb := vb) (vo := (fsaAdd vo 2 (fsaReadU16be cap vb vo err).2).1) (err := (fsaAdd vo 2 (fsaReadU16be cap vb vo err).2).2) (by rw [h1, h0.2.2]; exact he)',
        '  exact ⟨by omega, by omega, by rw [h2.2.2, h1, h0.2.2]⟩',
        'private theorem evalExtI_rtU16be_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {b : CExtBExpr} {off : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (hb : ∃ x, evalExtB cfg cap m env err b = some (x, err))',
        '    (ho : ∃ x, evalExtI cfg cap m env err off = some (x, err)) :',
        '    ∃ v, evalExtI cfg cap m env err (.rtU16be b off) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ 65535 := by',
        '  rcases hb with ⟨vb, hb⟩; rcases ho with ⟨vo, ho⟩',
        '  have hr := fsaReadU16be_err_bd (cap := cap) (vb := vb) (vo := vo) he',
        '  refine ⟨(fsaReadU16be cap vb vo err).1, ?_, hr.1, hr.2.1⟩',
        '  unfold evalExtI; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]',
        '  exact congrArg (fun e => some ((fsaReadU16be cap vb vo err).1, e)) hr.2.2',
        'private theorem evalExtI_rtU32be_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {b : CExtBExpr} {off : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (hb : ∃ x, evalExtB cfg cap m env err b = some (x, err))',
        '    (ho : ∃ x, evalExtI cfg cap m env err off = some (x, err)) :',
        '    ∃ v, evalExtI cfg cap m env err (.rtU32be b off) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ 4294967295 := by',
        '  rcases hb with ⟨vb, hb⟩; rcases ho with ⟨vo, ho⟩',
        '  have hr := fsaReadU32be_err_bd (cap := cap) (vb := vb) (vo := vo) he',
        '  refine ⟨(fsaReadU32be cap vb vo err).1, ?_, hr.1, hr.2.1⟩',
        '  unfold evalExtI; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]',
        '  exact congrArg (fun e => some ((fsaReadU32be cap vb vo err).1, e)) hr.2.2',
        'private theorem evalExtI_iteE_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {c t f : CExtIExpr} {lo hi : Int}',
        '    (hc : ∃ x, evalExtI cfg cap m env err c = some (x, err))',
        '    (ht : ∃ v, evalExtI cfg cap m env err t = some (v, err) ∧ lo ≤ v ∧ v ≤ hi)',
        '    (hf : ∃ v, evalExtI cfg cap m env err f = some (v, err) ∧ lo ≤ v ∧ v ≤ hi) :',
        '    ∃ v, evalExtI cfg cap m env err (.iteE c t f) = some (v, err) ∧ lo ≤ v ∧ v ≤ hi := by',
        '  rcases hc with ⟨vc, hc⟩; rcases ht with ⟨vt, ht, htlo, hthi⟩; rcases hf with ⟨vf, hf, hflo, hfhi⟩',
        '  unfold evalExtI; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '  split',
        '  · exact ⟨vt, ht, htlo, hthi⟩',
        '  · exact ⟨vf, hf, hflo, hfhi⟩',
        'private theorem evalExtI_subE_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    {lo1 hi1 lo2 hi2 : Int}',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err) ∧ lo1 ≤ v ∧ v ≤ hi1)',
        '    (hb : ∃ v, evalExtI cfg cap m env err b = some (v, err) ∧ lo2 ≤ v ∧ v ≤ hi2)',
        '    (h1 : inI64 lo1 ∧ inI64 hi1) (h2 : inI64 lo2 ∧ inI64 hi2) (h3 : inI64 (lo1 - hi2) ∧ inI64 (hi1 - lo2)) :',
        '    ∃ v, evalExtI cfg cap m env err (.subE a b) = some (v, err) ∧ (lo1 - hi2) ≤ v ∧ v ≤ (hi1 - lo2) := by',
        '  rcases ha with ⟨va, ha, hlo1, hhi1⟩; rcases hb with ⟨vb, hb, hlo2, hhi2⟩',
        '  refine ⟨va - vb, ?_, by omega, by omega⟩',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  have : inI64 va ∧ inI64 vb ∧ inI64 (va - vb) := by unfold inI64 Int64Min Int64Max at *; constructor <;> (try constructor) <;> omega',
        '  simp [this]',
        'private theorem evalExtI_bytesLen_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr} {hi : Nat}',
        '    (ha : ∃ bs, evalExtB cfg cap m env err a = some (bs, err) ∧ bs.length ≤ hi) :',
        '    ∃ v, evalExtI cfg cap m env err (.bytesLen a) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ Int.ofNat hi := by',
        '  rcases ha with ⟨bs, ha, hl⟩',
        '  exact ⟨Int.ofNat bs.length, by unfold evalExtI; rw [ha]; rfl, by simp only [Int.ofNat_eq_natCast]; omega, by simp only [Int.ofNat_eq_natCast]; omega⟩',
        'private theorem evalExtI_truncU_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (mod_ : Nat) {a : CExtIExpr}',
        '    (hm : 0 < mod_) (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) :',
        '    ∃ v, evalExtI cfg cap m env err (.truncU mod_ a) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ Int.ofNat (mod_ - 1) := by',
        '  rcases ha with ⟨va, ha⟩',
        '  have hne : mod_ ≠ 0 := Nat.ne_of_gt hm',
        '  refine ⟨fsaTruncU mod_ va, by unfold evalExtI; rw [ha]; rfl, ?_, ?_⟩',
        '  · unfold fsaTruncU; simp only [hne, ↓reduceIte]; exact Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hne)',
        '  · unfold fsaTruncU; simp only [hne, ↓reduceIte]',
        '    have hlt := Int.emod_lt_of_pos va (by change (0 : Int) < (mod_ : Int); omega)',
        '    simp only [Int.ofNat_eq_natCast] at hlt ⊢; omega',
        'private theorem evalExtI_bitAndU32_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr} {lo hi : Int}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err))',
        '    (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err) ∧ lo ≤ x ∧ x ≤ hi) (hlo : 0 ≤ lo) :',
        '    ∃ v, evalExtI cfg cap m env err (.bitAndU32 a b) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ hi := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb, hb1, hb2⟩',
        '  refine ⟨fsaBitAndU32 va vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb], ?_, ?_⟩',
        '  · unfold fsaBitAndU32; exact Int.natCast_nonneg _',
        '  · unfold fsaBitAndU32',
        '    have h2 : Nat.land (va.toNat % 4294967296) (vb.toNat % 4294967296) ≤ vb.toNat % 4294967296 := Nat.and_le_right',
        '    have h3 : vb.toNat % 4294967296 ≤ vb.toNat := Nat.mod_le _ _',
        '    simp only [Int.ofNat_eq_natCast]; omega',
        'private theorem evalExtI_bitAndU64_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr} {lo hi : Int}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err))',
        '    (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err) ∧ lo ≤ x ∧ x ≤ hi) (hlo : 0 ≤ lo) :',
        '    ∃ v, evalExtI cfg cap m env err (.bitAndU64 a b) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ hi := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb, hb1, hb2⟩',
        '  refine ⟨fsaBitAndU64 va vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb], ?_, ?_⟩',
        '  · unfold fsaBitAndU64; exact Int.natCast_nonneg _',
        '  · unfold fsaBitAndU64',
        '    have h2 : Nat.land va.toNat vb.toNat ≤ vb.toNat := Nat.and_le_right',
        '    simp only [Int.ofNat_eq_natCast]; omega',
        'private theorem evalExtI_shr_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sh : Nat) {a : CExtIExpr} {lo hi : Int}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err) ∧ lo ≤ x ∧ x ≤ hi) (hlo : 0 ≤ lo) :',
        '    ∃ v, evalExtI cfg cap m env err (.shr a sh) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ hi := by',
        '  rcases ha with ⟨va, ha, ha1, ha2⟩',
        '  refine ⟨fsaShr va sh, by unfold evalExtI; rw [ha]; rfl, ?_, ?_⟩',
        '  · unfold fsaShr; exact Int.natCast_nonneg _',
        '  · unfold fsaShr',
        '    have h1 : va.toNat >>> sh ≤ va.toNat := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _',
        '    simp only [Int.ofNat_eq_natCast]; omega',
        'private theorem evalExtI_rtAt_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {b : CExtBExpr} {off : CExtIExpr}',
        '    (he : err ≠ FSA_OK) (hb : ∃ x, evalExtB cfg cap m env err b = some (x, err))',
        '    (ho : ∃ x, evalExtI cfg cap m env err off = some (x, err)) :',
        '    ∃ v, evalExtI cfg cap m env err (.rtAt b off) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ 255 := by',
        '  rcases hb with ⟨vb, hb⟩; rcases ho with ⟨vo, ho⟩',
        '  have hne : (err == FSA_OK) = false := beq_false_of_ne he',
        '  refine ⟨(fsaAtOrZero cap vb vo err).1, ?_, ?_, ?_⟩',
        '  · unfold evalExtI; rw [hb]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]',
        '    unfold fsaAtOrZero; split',
        '    · simp [hne]',
        '    · split',
        '      · rfl',
        '      · cases vb[vo.toNat]? <;> rfl',
        '  · unfold fsaAtOrZero; split',
        '    · simp',
        '    · split',
        '      · simp',
        '      · cases vb[vo.toNat]? with',
        '        | none => simp',
        '        | some bb => exact Int.natCast_nonneg _',
        '  · unfold fsaAtOrZero; split',
        '    · simp',
        '    · split',
        '      · simp',
        '      · cases vb[vo.toNat]? with',
        '        | none => simp',
        '        | some bb => exact Int.ofNat_le.mpr (Nat.le_of_lt_succ bb.isLt)',
        'private theorem evalExtI_mulE_err_bd_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr} {llo lhi rlo rhi : Int}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err) ∧ llo ≤ x ∧ x ≤ lhi)',
        '    (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err) ∧ rlo ≤ x ∧ x ≤ rhi)',
        '    (hll : 0 ≤ llo) (hrl : 0 ≤ rlo) (hla : lhi ≤ Int64Max) (hrb : rhi ≤ Int64Max) (hprod : lhi * rhi ≤ Int64Max) :',
        '    ∃ v, evalExtI cfg cap m env err (.mulE a b) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ lhi * rhi := by',
        '  rcases ha with ⟨va, ha, ha1, ha2⟩; rcases hb with ⟨vb, hb, hb1, hb2⟩',
        '  have h0 : 0 ≤ va * vb := Int.mul_nonneg (by omega) (by omega)',
        '  have h1 : va * vb ≤ lhi * vb := Int.mul_le_mul_of_nonneg_right ha2 (by omega)',
        '  have h2 : lhi * vb ≤ lhi * rhi := Int.mul_le_mul_of_nonneg_left hb2 (by omega)',
        '  have hle : va * vb ≤ lhi * rhi := Int.le_trans h1 h2',
        '  have hi_a : inI64 va := by unfold inI64 Int64Min Int64Max at *; omega',
        '  have hi_b : inI64 vb := by unfold inI64 Int64Min Int64Max at *; omega',
        '  have hi_p : inI64 (va * vb) := by unfold inI64 Int64Min Int64Max at *; omega',
        '  exact ⟨va * vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [Option.bind, Bind.bind, hi_a, hi_b, hi_p], h0, hle⟩',
        'private theorem evalExtB_len_err_of_le {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr} {hi : Nat}',
        '    (ha : ∃ bs, evalExtB cfg cap m env err a = some (bs, err)) (hl : ∀ bs, evalExtB cfg cap m env err a = some (bs, err) → bs.length ≤ hi) :',
        '    ∃ bs, evalExtB cfg cap m env err a = some (bs, err) ∧ bs.length ≤ hi := by',
        '  rcases ha with ⟨bs, h⟩; exact ⟨bs, h, hl bs h⟩',
        'private theorem evalExtB_rtSlice_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (he : err ≠ FSA_OK)',
        '    {a : CExtBExpr} {off cnt : CExtIExpr}',
        '    (ha : ∃ bs, evalExtB cfg cap m env err a = some (bs, err))',
        '    (ho : ∃ v, evalExtI cfg cap m env err off = some (v, err))',
        '    (hc : ∃ v, evalExtI cfg cap m env err cnt = some (v, err)) :',
        '    ∃ bs, evalExtB cfg cap m env err (.rtSlice a off cnt) = some (bs, err) ∧ bs.length ≤ cap := by',
        '  rcases ha with ⟨ba, ha⟩; rcases ho with ⟨vo, ho⟩; rcases hc with ⟨vc, hc⟩',
        '  unfold evalExtB; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [ho]; dsimp only [Option.bind, Bind.bind]; rw [hc]',
        '  dsimp only [Option.bind, Bind.bind]',
        '  refine ⟨(fsaSliceSub cap ba vo vc err).1, by congr 1; exact Prod.ext rfl (fsaSliceSub_err_of_ne _ _ _ _ _ he), ?_⟩',
        '  unfold fsaSliceSub FSA_OK at *; split',
        '  · simp [show ¬ err = 0 by omega]',
        '  · simp only [List.length_take, List.length_drop]; exact Nat.le_trans (Nat.min_le_right _ _) (by omega)',
        'private theorem evalExtB_concatv_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (he : err ≠ FSA_OK)',
        '    {ps : List CExtBExpr}',
        '    (hp : ∃ bs, evalExtBList cfg cap m env err ps = some (bs, err)) :',
        '    ∃ bs, evalExtB cfg cap m env err (.rtConcatv ps) = some (bs, err) ∧ bs.length ≤ cap := by',
        '  rcases hp with ⟨psv, hp⟩',
        '  unfold evalExtB; rw [hp]; dsimp only [Option.bind, Bind.bind]',
        '  exact ⟨[], by unfold fsaConcatv; simp [he], by simp⟩',
        'private theorem evalExtI_lit_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (v : Int) :',
        '    ∃ x, evalExtI cfg cap m env err (.litInt v) = some (x, err) ∧ v ≤ x ∧ x ≤ v := ⟨v, rfl, by omega, by omega⟩',
        'private theorem evalExtI_locInt_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (id : Nat) {lo hi : Int}',
        '    (h : lo ≤ env.locInt id ∧ env.locInt id ≤ hi) :',
        '    ∃ x, evalExtI cfg cap m env err (.locInt id) = some (x, err) ∧ lo ≤ x ∧ x ≤ hi := ⟨env.locInt id, rfl, h.1, h.2⟩',
        'private theorem evalExtI_bytesLen_err_any_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr}',
        '    (ha : ∃ bs, evalExtB cfg cap m env err a = some (bs, err))',
        '    (hle : ∀ bs, evalExtB cfg cap m env err a = some (bs, err) → bs.length ≤ cap) :',
        '    ∃ v, evalExtI cfg cap m env err (.bytesLen a) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ Int.ofNat cap := by',
        '  rcases ha with ⟨bs, ha⟩',
        '  exact ⟨Int.ofNat bs.length, by unfold evalExtI; rw [ha]; rfl, by simp only [Int.ofNat_eq_natCast]; omega, by have := hle bs ha; simp only [Int.ofNat_eq_natCast]; omega⟩',
        'private theorem evalExtB_err_bd_lit {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (bs : Bytes) :',
        '    ∃ x, evalExtB cfg cap m env err (.litBytes bs) = some (x, err) ∧ x.length ≤ bs.length := ⟨bs, rfl, by omega⟩',
        'private theorem evalExtB_err_bd_bvar {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sl : Nat) {hi : Nat}',
        '    (h : (m.bvars sl).length ≤ hi) :',
        '    ∃ x, evalExtB cfg cap m env err (.bvar sl) = some (x, err) ∧ x.length ≤ hi := ⟨m.bvars sl, rfl, h⟩',
        'private theorem evalExtB_err_bd_evBytes {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sl : Nat) {hi : Nat}',
        '    (h : (env.evBytes sl).length ≤ hi) :',
        '    ∃ x, evalExtB cfg cap m env err (.evBytes sl) = some (x, err) ∧ x.length ≤ hi := ⟨env.evBytes sl, rfl, h⟩',
        'private theorem evalExtB_err_bd_loc {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (id : Nat) {hi : Nat}',
        '    (h : (env.locBytes id).length ≤ hi) :',
        '    ∃ x, evalExtB cfg cap m env err (.locBytes id) = some (x, err) ∧ x.length ≤ hi := ⟨env.locBytes id, rfl, h⟩',
        'private theorem evalExtB_err_bd_ite {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {c : CExtIExpr} {t f : CExtBExpr} {hi : Nat}',
        '    (hc : ∃ v, evalExtI cfg cap m env err c = some (v, err))',
        '    (ht : ∃ bs, evalExtB cfg cap m env err t = some (bs, err) ∧ bs.length ≤ hi)',
        '    (hf : ∃ bs, evalExtB cfg cap m env err f = some (bs, err) ∧ bs.length ≤ hi) :',
        '    ∃ bs, evalExtB cfg cap m env err (.iteB c t f) = some (bs, err) ∧ bs.length ≤ hi := by',
        '  rcases hc with ⟨vc, hc⟩; unfold evalExtB; rw [hc]; dsimp only [Option.bind, Bind.bind]; split',
        '  · exact ht',
        '  · exact hf',
        'private theorem evalExtB_err_bd_pack8 {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr}',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err)) :',
        '    ∃ bs, evalExtB cfg cap m env err (.pack8 a) = some (bs, err) ∧ bs.length ≤ 1 := by',
        '  rcases ha with ⟨v, hv⟩; exact ⟨fsaPack8 v, by simp [evalExtB, hv], by unfold fsaPack8; simp⟩',
        'private theorem evalExtB_err_bd_pack16 {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr}',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err)) :',
        '    ∃ bs, evalExtB cfg cap m env err (.pack16 a) = some (bs, err) ∧ bs.length ≤ 2 := by',
        '  rcases ha with ⟨v, hv⟩; exact ⟨fsaPack16 v, by simp [evalExtB, hv], by unfold fsaPack16; simp⟩',
        'private theorem evalExtB_err_bd_pack32 {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtIExpr}',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err)) :',
        '    ∃ bs, evalExtB cfg cap m env err (.pack32 a) = some (bs, err) ∧ bs.length ≤ 4 := by',
        '  rcases ha with ⟨v, hv⟩; exact ⟨fsaPack32 v, by simp [evalExtB, hv], by unfold fsaPack32; simp⟩',
        'private theorem evalExtB_err_bd_mono {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a : CExtBExpr} {h1 h2 : Nat}',
        '    (ha : ∃ bs, evalExtB cfg cap m env err a = some (bs, err) ∧ bs.length ≤ h1) (hle : h1 ≤ h2) :',
        '    ∃ bs, evalExtB cfg cap m env err a = some (bs, err) ∧ bs.length ≤ h2 := by',
        '  rcases ha with ⟨bs, ha, hb⟩; exact ⟨bs, ha, Nat.le_trans hb hle⟩',
        'private theorem evalExtI_memo_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sl : Nat) {a : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.memoI sl a) = some (x, err) := ha',
        'private theorem evalExtI_bitAndU32_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.bitAndU32 a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨_, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        'private theorem evalExtI_bitAndU64_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.bitAndU64 a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨_, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        'private theorem evalExtI_bitOr_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.bitOr a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨_, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        'private theorem evalExtI_truncU_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (mod_ : Nat) {a : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.truncU mod_ a) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; exact ⟨_, by unfold evalExtI; rw [ha]; rfl⟩',
        'private theorem evalExtI_shr_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sh : Nat) {a : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.shr a sh) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; exact ⟨_, by unfold evalExtI; rw [ha]; rfl⟩',
        'private theorem evalExtI_shl_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sh : Nat) {a : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.shl a sh) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; exact ⟨_, by unfold evalExtI; rw [ha]; rfl⟩',
        'private theorem evalExtI_seqAdd_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.seqAdd a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨_, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        'private theorem evalExtI_seqDist_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.seqDist a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨_, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        'private theorem evalExtI_seqLt_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.seqLt a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨_, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        'private theorem evalExtI_seqLe_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.seqLe a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨_, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        'private theorem evalExtI_seqCmp_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.seqComparable a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨_, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]⟩',
        'private theorem evalExtI_rtAddCert_strict_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (hs : cfg.strictArith = true) (he : err ≠ FSA_OK)',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtAddCert a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨(fsaAdd va vb err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp only [Option.bind, Bind.bind, hs, ↓reduceIte]; exact congrArg some (Prod.ext rfl (fsaAdd_err_of_ne va vb err he))⟩',
        'private theorem evalExtI_rtSubCert_strict_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (hs : cfg.strictArith = true) (he : err ≠ FSA_OK)',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtSubCert a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨(fsaSub va vb err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp only [Option.bind, Bind.bind, hs, ↓reduceIte]; exact congrArg some (Prod.ext rfl (fsaSub_err_of_ne va vb err he))⟩',
        'private theorem evalExtI_rtMulCert_strict_err {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    (hs : cfg.strictArith = true) (he : err ≠ FSA_OK)',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err)) (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err)) :',
        '    ∃ x, evalExtI cfg cap m env err (.rtMulCert a b) = some (x, err) := by',
        '  rcases ha with ⟨va, ha⟩; rcases hb with ⟨vb, hb⟩',
        '  exact ⟨(fsaMul va vb err).1, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp only [Option.bind, Bind.bind, hs, ↓reduceIte]; exact congrArg some (Prod.ext rfl (fsaMul_err_of_ne va vb err he))⟩',
        'private theorem evalExtI_svar_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} (sl : Nat) {lo hi : Int}',
        '    (hbd : lo ≤ m.svars sl ∧ m.svars sl ≤ hi) :',
        '    ∃ v, evalExtI cfg cap m env err (.stateVar sl) = some (v, err) ∧ lo ≤ v ∧ v ≤ hi := ⟨m.svars sl, rfl, hbd.1, hbd.2⟩',
        'private theorem evalExtI_rtAddCert_fast_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    {lo1 hi1 lo2 hi2 : Int} (hs : cfg.strictArith = false)',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err) ∧ lo1 ≤ v ∧ v ≤ hi1)',
        '    (hb : ∃ v, evalExtI cfg cap m env err b = some (v, err) ∧ lo2 ≤ v ∧ v ≤ hi2)',
        '    (h1 : inI64 lo1 ∧ inI64 hi1) (h2 : inI64 lo2 ∧ inI64 hi2) (h3 : inI64 (lo1 + lo2) ∧ inI64 (hi1 + hi2)) :',
        '    ∃ v, evalExtI cfg cap m env err (.rtAddCert a b) = some (v, err) ∧ (lo1 + lo2) ≤ v ∧ v ≤ (hi1 + hi2) := by',
        '  rcases ha with ⟨va, ha, hlo1, hhi1⟩; rcases hb with ⟨vb, hb, hlo2, hhi2⟩',
        '  refine ⟨va + vb, ?_, by omega, by omega⟩',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  have hh : inI64 va ∧ inI64 vb ∧ inI64 (va + vb) := by unfold inI64 Int64Min Int64Max at *; constructor <;> (try constructor) <;> omega',
        '  simp [Option.bind, Bind.bind, hs, fsaAddCertFast, hh]',
        'private theorem evalExtI_rtSubCert_fast_err_bd {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr}',
        '    {lo1 hi1 lo2 hi2 : Int} (hs : cfg.strictArith = false)',
        '    (ha : ∃ v, evalExtI cfg cap m env err a = some (v, err) ∧ lo1 ≤ v ∧ v ≤ hi1)',
        '    (hb : ∃ v, evalExtI cfg cap m env err b = some (v, err) ∧ lo2 ≤ v ∧ v ≤ hi2)',
        '    (h1 : inI64 lo1 ∧ inI64 hi1) (h2 : inI64 lo2 ∧ inI64 hi2) (h3 : inI64 (lo1 - hi2) ∧ inI64 (hi1 - lo2)) :',
        '    ∃ v, evalExtI cfg cap m env err (.rtSubCert a b) = some (v, err) ∧ (lo1 - hi2) ≤ v ∧ v ≤ (hi1 - lo2) := by',
        '  rcases ha with ⟨va, ha, hlo1, hhi1⟩; rcases hb with ⟨vb, hb, hlo2, hhi2⟩',
        '  refine ⟨va - vb, ?_, by omega, by omega⟩',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]',
        '  have hh : inI64 va ∧ inI64 vb ∧ inI64 (va - vb) := by unfold inI64 Int64Min Int64Max at *; constructor <;> (try constructor) <;> omega',
        '  simp [Option.bind, Bind.bind, hs, fsaSubCertFast, hh]',
        'private theorem evalExtI_rtMulCert_fast_err_bd_nn {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {err : Int} {a b : CExtIExpr} {llo lhi rlo rhi : Int}',
        '    (hs : cfg.strictArith = false)',
        '    (ha : ∃ x, evalExtI cfg cap m env err a = some (x, err) ∧ llo ≤ x ∧ x ≤ lhi)',
        '    (hb : ∃ x, evalExtI cfg cap m env err b = some (x, err) ∧ rlo ≤ x ∧ x ≤ rhi)',
        '    (hll : 0 ≤ llo) (hrl : 0 ≤ rlo) (hla : lhi ≤ Int64Max) (hrb : rhi ≤ Int64Max) (hprod : lhi * rhi ≤ Int64Max) :',
        '    ∃ v, evalExtI cfg cap m env err (.rtMulCert a b) = some (v, err) ∧ (0 : Int) ≤ v ∧ v ≤ lhi * rhi := by',
        '  rcases ha with ⟨va, ha, ha1, ha2⟩; rcases hb with ⟨vb, hb, hb1, hb2⟩',
        '  have h0 : 0 ≤ va * vb := Int.mul_nonneg (by omega) (by omega)',
        '  have h1 : va * vb ≤ lhi * vb := Int.mul_le_mul_of_nonneg_right ha2 (by omega)',
        '  have h2 : lhi * vb ≤ lhi * rhi := Int.mul_le_mul_of_nonneg_left hb2 (by omega)',
        '  have hle : va * vb ≤ lhi * rhi := Int.le_trans h1 h2',
        '  have hi_a : inI64 va := by unfold inI64 Int64Min Int64Max at *; omega',
        '  have hi_b : inI64 vb := by unfold inI64 Int64Min Int64Max at *; omega',
        '  have hi_p : inI64 (va * vb) := by unfold inI64 Int64Min Int64Max at *; omega',
        '  exact ⟨va * vb, by unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [Option.bind, Bind.bind, hs, fsaMulCertFast, hi_a, hi_b, hi_p], h0, hle⟩',
        '',
        'private theorem fsa_byteAt_range (bs : Bytes) (off : Int) : 0 ≤ FormalSpecAgent.byteAt bs off ∧ FormalSpecAgent.byteAt bs off ≤ 255 := by',
        '  unfold FormalSpecAgent.byteAt',
        '  split',
        '  · exact ⟨by decide, by decide⟩',
        '  · have h := (bs.getD off.toNat 0).isLt; simp only [Int.ofNat_eq_natCast]; omega',
        '',
        'private theorem inI64_byteAt (bs : Bytes) (off : Int) : inI64 (FormalSpecAgent.byteAt bs off) := by',
        '  have h := fsa_byteAt_range bs off; unfold inI64 Int64Min Int64Max; omega',
        '',
        'private theorem inI64_fsaBitAndU64_of_le (a b : Int) (hi : Int) (hb : 0 ≤ b ∧ b ≤ hi) (hhi : hi ≤ Int64Max) : inI64 (fsaBitAndU64 a b) := by',
        '  unfold fsaBitAndU64 inI64 Int64Min Int64Max at *',
        '  rcases hb with ⟨hb0, hb1⟩',
        '  have h : Nat.land a.toNat b.toNat ≤ b.toNat := Nat.and_le_right',
        '  simp only [Int.ofNat_eq_natCast]; omega',
        '',
        'private theorem inI64_fsaBitAndU32_of_le (a b : Int) (hi : Int) (hb : 0 ≤ b ∧ b ≤ hi) (hhi : hi ≤ Int64Max) : inI64 (fsaBitAndU32 a b) := by',
        '  unfold fsaBitAndU32 inI64 Int64Min Int64Max at *',
        '  rcases hb with ⟨hb0, hb1⟩',
        '  have h1 : Nat.land (a.toNat % 4294967296) (b.toNat % 4294967296) ≤ b.toNat % 4294967296 := Nat.and_le_right',
        '  have h2 := Nat.mod_le b.toNat 4294967296',
        '  simp only [Int.ofNat_eq_natCast]; omega',
        '',
        'private theorem fsaBitAndU64_range_of_le (a b hi : Int) (hb0 : 0 ≤ b) (hb1 : b ≤ hi) : 0 ≤ fsaBitAndU64 a b ∧ fsaBitAndU64 a b ≤ hi := by',
        '  unfold fsaBitAndU64',
        '  have h : Nat.land a.toNat b.toNat ≤ b.toNat := Nat.and_le_right',
        '  simp only [Int.ofNat_eq_natCast]; omega',
        '',
        'private theorem fsaBitAndU32_range_of_le (a b hi : Int) (hb0 : 0 ≤ b) (hb1 : b ≤ hi) : 0 ≤ fsaBitAndU32 a b ∧ fsaBitAndU32 a b ≤ hi := by',
        '  unfold fsaBitAndU32',
        '  have h1 : Nat.land (a.toNat % 4294967296) (b.toNat % 4294967296) ≤ b.toNat % 4294967296 := Nat.and_le_right',
        '  have h2 := Nat.mod_le b.toNat 4294967296',
        '  simp only [Int.ofNat_eq_natCast]; omega',
        '',
        'private theorem inI64_sub_of_nonneg_bitAnd64 (x y k : Int) (hx0 : 0 ≤ x) (hx1 : x ≤ Int64Max) (hk0 : 0 ≤ k) (hk1 : k ≤ Int64Max) :',
        '    inI64 (x - fsaBitAndU64 y k) := by',
        '  have h := fsaBitAndU64_range_of_le y k k hk0 (Int.le_refl k)',
        '  unfold inI64 Int64Min Int64Max at *; omega',
        '',
        'private theorem inI64_sub_of_nonneg_bitAnd32 (x y k : Int) (hx0 : 0 ≤ x) (hx1 : x ≤ Int64Max) (hk0 : 0 ≤ k) (hk1 : k ≤ Int64Max) :',
        '    inI64 (x - fsaBitAndU32 y k) := by',
        '  have h := fsaBitAndU32_range_of_le y k k hk0 (Int.le_refl k)',
        '  unfold inI64 Int64Min Int64Max at *; omega',
        '',
        'private theorem emod_256_bounds (x : Int) : 0 ≤ x % 256 ∧ x % 256 ≤ 255 :=',
        '  ⟨Int.emod_nonneg x (by decide), by have := Int.emod_lt_of_pos x (by decide : (0 : Int) < 256); omega⟩',
        '',
        'private theorem emod_256_emod_8 (x : Int) : x % 256 % 8 = x % 8 :=',
        '  Int.emod_emod_of_dvd x (by decide : (8 : Int) ∣ 256)',
        '',
        'private theorem decide_any_eq_true {p : Prop} {inst : Decidable p} : (@decide p inst = true) = p :=',
        '  @decide_eq_true_eq p inst',
        '',
        'private theorem decide_any_eq_false {p : Prop} {inst : Decidable p} : (@decide p inst = false) = ¬p :=',
        '  propext (@decide_eq_false_iff_not p inst)',
        '',
        'private theorem fsaBitAndU64_7_bitAnd32_255_trunc_eq (x : Int) :',
        '    fsaBitAndU64 (fsaBitAndU32 (fsaTruncU 65536 x) 255) 7 = x % 8 := by',
        '  have ht0 : 0 ≤ fsaTruncU 65536 x := Int.emod_nonneg x (by decide)',
        '  have ht_eq : (↑(fsaTruncU 65536 x).toNat : Int) = fsaTruncU 65536 x := Int.toNat_of_nonneg ht0',
        '  have h2 : fsaBitAndU32 (fsaTruncU 65536 x) 255 = (fsaTruncU 65536 x) % 256 := by',
        '    unfold fsaBitAndU32',
        '    change Int.ofNat (((fsaTruncU 65536 x).toNat % 4294967296) &&& 255) = _',
        '    rw [Nat.and_two_pow_sub_one_eq_mod _ 8, show (2 : Nat) ^ 8 = 256 from rfl,',
        '      Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 4294967296)]',
        '    rw [← ht_eq]',
        '    exact Int.natCast_emod _ 256',
        '  rw [h2, fsaBitAndU64_7_eq_mod8 _ (Int.emod_nonneg _ (by decide)),',
        '    Int.emod_emod_of_dvd _ (by decide : (8 : Int) ∣ 256)]',
        '  exact Int.emod_emod_of_dvd x (by decide : (8 : Int) ∣ 65536)',
        '',
        'private theorem evalExtInvs_cons_true {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} {e : CExtIExpr} {rest : List CExtIExpr} {p : Bool}',
        '    (he : evalExtI cfg cap m env FSA_OK e = some (if p then 1 else 0, FSA_OK))',
        '    (hp : p = true)',
        '    (hrest : evalExtInvs cfg cap m env FSA_OK rest = some (true, FSA_OK)) :',
        '    evalExtInvs cfg cap m env FSA_OK (e :: rest) = some (true, FSA_OK) := by',
        '  subst hp; unfold evalExtInvs; rw [he]; simpa [FSA_OK] using hrest',
        '',
        'private theorem u16be_range (bs : Bytes) (off : Int) :',
        '    0 ≤ FormalSpecAgent.byteAt bs off * 256 + FormalSpecAgent.byteAt bs (off + 1) ∧',
        '    FormalSpecAgent.byteAt bs off * 256 + FormalSpecAgent.byteAt bs (off + 1) ≤ 65535 := by',
        '  have := fsa_byteAt_range bs off; have := fsa_byteAt_range bs (off + 1); omega',
        '',
        'private theorem u32be_range (bs : Bytes) (off : Int) :',
        '    0 ≤ (FormalSpecAgent.byteAt bs off * 256 + FormalSpecAgent.byteAt bs (off + 1)) * 65536 +',
        '        (FormalSpecAgent.byteAt bs (off + 2) * 256 + FormalSpecAgent.byteAt bs (off + 3)) ∧',
        '    (FormalSpecAgent.byteAt bs off * 256 + FormalSpecAgent.byteAt bs (off + 1)) * 65536 +',
        '        (FormalSpecAgent.byteAt bs (off + 2) * 256 + FormalSpecAgent.byteAt bs (off + 3)) ≤ 4294967295 := by',
        '  have := fsa_byteAt_range bs off; have := fsa_byteAt_range bs (off + 1)',
        '  have := fsa_byteAt_range bs (off + 2); have := fsa_byteAt_range bs (off + 3); omega',
        '',
        'private theorem ite_one_zero_eq_zero {p : Prop} [Decidable p] : ((if p then (1 : Int) else 0) = 0) ↔ ¬p := by',
        '  by_cases h : p <;> simp [h]',
        'private theorem ite_one_zero_ne_zero {p : Prop} [Decidable p] : ((if p then (1 : Int) else 0) ≠ 0) ↔ p := by',
        '  by_cases h : p <;> simp [h]',
        'private theorem ite_zero_one_eq_zero {p : Prop} [Decidable p] : ((if p then (0 : Int) else 1) = 0) ↔ p := by',
        '  by_cases h : p <;> simp [h]',
        'private theorem ite_eq_zero_iff {p : Prop} [Decidable p] (a b : Int) :',
        '    ((if p then a else b) = 0) ↔ ((p ∧ a = 0) ∨ (¬p ∧ b = 0)) := by',
        '  by_cases h : p <;> simp [h]',
        '',
        'private theorem fsaTruncU_range (modulus : Nat) (x : Int) (hm : 0 < modulus) :',
        '    0 ≤ fsaTruncU modulus x ∧ fsaTruncU modulus x < Int.ofNat modulus := by',
        '  rw [fsaTruncU_eq_emod modulus x (Nat.ne_of_gt hm)]; simp only [Int.ofNat_eq_natCast]; constructor',
        '  · exact Int.emod_nonneg x (by omega)',
        '  · exact Int.emod_lt_of_pos x (by omega)',
        '',
        'private theorem fsaShr_range (x : Int) (sh : Nat) (h0 : 0 ≤ x) :',
        '    0 ≤ fsaShr x sh ∧ fsaShr x sh ≤ x := by',
        '  unfold fsaShr',
        '  simp only [Int.ofNat_eq_natCast, Nat.shiftRight_eq_div_pow]',
        '  constructor',
        '  · exact Int.natCast_nonneg _',
        '  · have h := Nat.div_le_self x.toNat (2 ^ sh); omega',
        '',
        'private theorem fsaShr_truncU_range (m : Nat) (a : Int) (sh : Nat) (hm : 0 < m) :',
        '    0 ≤ fsaShr (fsaTruncU m a) sh ∧ fsaShr (fsaTruncU m a) sh < Int.ofNat m := by',
        '  have ht := fsaTruncU_range m a hm',
        '  have hs := fsaShr_range (fsaTruncU m a) sh ht.1',
        '  omega',
        '',
        'private theorem fsaShr_byteAt_range (bs : Bytes) (off : Int) (sh : Nat) :',
        '    0 ≤ fsaShr (byteAt bs off) sh ∧ fsaShr (byteAt bs off) sh ≤ 255 := by',
        '  have hb := fsa_byteAt_range bs off',
        '  have hs := fsaShr_range (byteAt bs off) sh hb.1',
        '  omega',
        '',
        'private theorem fsaShr_truncU_eq (m : Nat) (v : Int) (sh : Nat) (hm : 0 < m) :',
        '    fsaShr (fsaTruncU m v) sh = (v % Int.ofNat m) / Int.ofNat (2 ^ sh) := by',
        '  rw [fsaTruncU_eq_emod m v (Nat.ne_of_gt hm)]',
        '  unfold fsaShr',
        '  have hnn : 0 ≤ v % Int.ofNat m := Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hm))',
        '  rw [Nat.shiftRight_eq_div_pow]',
        '  rw [Int.ofNat_eq_natCast, Int.natCast_ediv]',
        '  exact congrArg (· / Int.ofNat (2 ^ sh)) (Int.toNat_of_nonneg hnn)',
        '',
        'private theorem inI64_fsaShr_truncU (m : Nat) (a : Int) (sh : Nat) (hm : 0 < m) (hcap : m ≤ 9223372036854775808) :',
        '    inI64 (fsaShr (fsaTruncU m a) sh) := by',
        '  have hs := fsaShr_truncU_range m a sh hm',
        '  unfold inI64 Int64Min Int64Max',
        '  have hm_eq : Int.ofNat m = (m : Int) := rfl',
        '  omega',
        '',
        'private theorem inI64_fsaShr_byteAt (bs : Bytes) (off : Int) (sh : Nat) :',
        '    inI64 (fsaShr (byteAt bs off) sh) := by',
        '  have hs := fsaShr_byteAt_range bs off sh',
        '  unfold inI64 Int64Min Int64Max; omega',
        '',
        'private theorem fsaTruncU_emod (m : Nat) (v : Int) [NeZero m] :',
        '    fsaTruncU m v = v % (m : Int) := by',
        '  simpa [Int.ofNat_eq_natCast] using fsaTruncU_eq_emod m v (NeZero.ne m)',
        '',
        'private theorem fsaShr_truncU_div (m : Nat) (v : Int) (sh : Nat) [NeZero m] :',
        '    fsaShr (fsaTruncU m v) sh = (v % (m : Int)) / ((2 ^ sh : Nat) : Int) := by',
        '  simpa [Int.ofNat_eq_natCast] using fsaShr_truncU_eq m v sh (Nat.pos_of_ne_zero (NeZero.ne m))',
        '',
        '@[simp] private theorem valueOps_pack8_len (x : Int) : (ValueOps.pack8 x).length = 1 := rfl',
        '@[simp] private theorem valueOps_pack16_len (x : Int) : (ValueOps.pack16 x).length = 2 := rfl',
        '@[simp] private theorem valueOps_pack32_len (x : Int) : (ValueOps.pack32 x).length = 4 := rfl',
        '',
        'private theorem fsaShr_nonneg_of_nonneg (x : Int) (sh : Nat) (h0 : 0 ≤ x) : 0 ≤ fsaShr x sh :=',
        '  (fsaShr_range x sh h0).1',
        '',
        'private theorem fsaTruncU_nonneg (modulus : Nat) (x : Int) (hm : 0 < modulus) : 0 ≤ fsaTruncU modulus x :=',
        '  (fsaTruncU_range modulus x hm).1',
        '',
        'private theorem evalExtI_le_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.leE a b) = some (if decide (vb ≥ va) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [ge_iff_le]',
        '',
        'private theorem evalExtI_ge_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.geE a b) = some (if decide (va ≥ vb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp',
        '',
        'private theorem evalExtI_lt_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.ltE a b) = some (if decide (va < vb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp',
        '',
        'private theorem evalExtI_sliceEq_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtBExpr} {ba bb : Bytes}',
        '    (ha : evalExtB cfg cap m env FSA_OK a = some (ba, FSA_OK))',
        '    (hb : evalExtB cfg cap m env FSA_OK b = some (bb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.sliceEq a b) = some (if decide (ba = bb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [fsaSliceEq]',
        '',
        'private theorem evalExtI_bytesLen_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {b : CExtBExpr} {bs : Bytes}',
        '    (hb : evalExtB cfg cap m env FSA_OK b = some (bs, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.bytesLen b) = some (Int.ofNat bs.length, FSA_OK) := by',
        '  unfold evalExtI; rw [hb]; rfl',
        '',
        'private theorem evalExtI_lit_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (v : Int) :',
        '    evalExtI cfg cap m env FSA_OK (.litInt v) = some (v, FSA_OK) := rfl',
        '',
        'private theorem evalExtI_svar_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (sl : Nat) :',
        '    evalExtI cfg cap m env FSA_OK (.stateVar sl) = some (m.svars sl, FSA_OK) := rfl',
        '',
        'private theorem evalExtI_evInt_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (sl : Nat) :',
        '    evalExtI cfg cap m env FSA_OK (.evInt sl) = some (env.evInt sl, FSA_OK) := rfl',
        '',
        'private theorem evalExtB_lit_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (bs : Bytes) :',
        '    evalExtB cfg cap m env FSA_OK (.litBytes bs) = some (bs, FSA_OK) := rfl',
        '',
        'private theorem evalExtB_bvar_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (sl : Nat) :',
        '    evalExtB cfg cap m env FSA_OK (.bvar sl) = some (m.bvars sl, FSA_OK) := rfl',
        '',
        'private theorem evalExtB_evBytes_eq {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv} (sl : Nat) :',
        '    evalExtB cfg cap m env FSA_OK (.evBytes sl) = some (env.evBytes sl, FSA_OK) := rfl',
        '',
        'private theorem evalExtI_eq_bool_iff (cfg : CExtRuntimeCfg) (cap : Nat) (m : CExtMachine) (env : CExtEnv)',
        '    (a : CExtIExpr) (p q : Bool)',
        '    (h : evalExtI cfg cap m env FSA_OK a = some (if p then 1 else 0, FSA_OK)) (heq : p = q) :',
        '    evalExtI cfg cap m env FSA_OK a = some (if q then 1 else 0, FSA_OK) := by rw [← heq]; exact h',
        '',
        'private theorem evalExtGuard_of_bool (cfg : CExtRuntimeCfg) (cm : CExtModule)',
        '    (m : CExtMachine) (env : CExtEnv) (gi : Nat) (g : CExtIExpr) (p : Bool)',
        '    (hg : cm.guards[gi]? = some g)',
        '    (he : evalExtI cfg cm.byteCap m env FSA_OK g = some (if p then 1 else 0, FSA_OK)) :',
        '    evalExtGuard cfg cm m env FSA_OK gi = some (p, FSA_OK) := by',
        '  unfold evalExtGuard; rw [hg]; dsimp only; rw [he]; cases p <;> simp',
        '',
        'private theorem take_len_le {α : Type} (xs : List α) (n : Nat) : (xs.take n).length ≤ n := by',
        '  rw [List.length_take]; exact Nat.min_le_left _ _',
        '',
        'private theorem fsaSliceSub_of_le (cap : Nat) (bs : Bytes) (off cnt : Int) (h : bs.length ≤ cap) :',
        '    fsaSliceSub cap bs off cnt FSA_OK = (byteSlice bs off cnt, FSA_OK) :=',
        '  fsaSliceSub_eq_byteSlice cap bs off cnt h',
        '',
        'private theorem fsaSliceSub_snd_of_le (cap : Nat) (bs : Bytes) (off cnt err : Int) (h : bs.length ≤ cap) :',
        '    (fsaSliceSub cap bs off cnt err).snd = err := by',
        '  unfold fsaSliceSub; simp [show ¬ bs.length > cap by omega]',
        '',
        'private theorem fsa_decide_decide_false {p : Prop} {i1 i2 : Decidable p} {i3 : Decidable (@decide p i1 = false)}',
        '    (h1 : @decide (@decide p i1 = false) i3 = true) (h2 : ¬@decide p i2 = false) : False := by',
        '  have hi : i1 = i2 := Subsingleton.elim _ _; subst hi; exact h2 (of_decide_eq_true h1)',
        '',
        'private theorem fsa_not_decide_decide_false {p : Prop} {i1 i2 : Decidable p} {i3 : Decidable (@decide p i1 = false)}',
        '    (h1 : ¬@decide (@decide p i1 = false) i3 = true) (h2 : @decide p i2 = false) : False := by',
        '  have hi : i1 = i2 := Subsingleton.elim _ _; subst hi; exact h1 (decide_eq_true h2)',
        '',
        'private theorem fsa_if_decide_pos {α : Type} {p : Prop} {i1 i2 : Decidable p} {i3 : Decidable (@decide p i1 = false)}',
        '    {a b : α} (h : @decide (@decide p i1 = false) i3 = true) :',
        '    (if @decide p i2 = false then a else b) = a := by',
        '  have hi : i1 = i2 := Subsingleton.elim _ _; rw [← hi]',
        '  have hf : @decide p i1 = false := of_decide_eq_true h',
        '  simp [hf]',
        '',
        'private theorem fsa_if_decide_neg {α : Type} {p : Prop} {i1 i2 : Decidable p} {i3 : Decidable (@decide p i1 = false)}',
        '    {a b : α} (h : ¬@decide (@decide p i1 = false) i3 = true) :',
        '    (if @decide p i2 = false then a else b) = b := by',
        '  have hi : i1 = i2 := Subsingleton.elim _ _; rw [← hi]',
        '  have hne : ¬(@decide p i1 = false) := fun hf => h (decide_eq_true hf)',
        '  simp [hne]',
        '',
        'private theorem fsa_decide_true_of_not_decide_false {p : Prop} {i1 i2 : Decidable p} {i3 : Decidable (@decide p i1 = false)}',
        '    (h : ¬@decide (@decide p i1 = false) i3 = true) : @decide p i2 = true := by',
        '  have hi : i1 = i2 := Subsingleton.elim _ _; rw [← hi]',
        '  cases hd : @decide p i1 with',
        '  | true => rfl',
        '  | false => exfalso; exact h (decide_eq_true hd)',
        '',
        'private theorem eval_choose_boolNot_intLe {k : Kind} (a b : Expr .integer) (t f : Expr k) (ctx : Context) :',
        '    TypedIR.eval (Expr.choose k (Expr.boolNot (Expr.intLe a b)) t f) ctx =',
        '    if ¬(TypedIR.eval a ctx ≤ TypedIR.eval b ctx) then TypedIR.eval t ctx else TypedIR.eval f ctx := by',
        '  simp only [TypedIR.eval]',
        '  by_cases h : TypedIR.eval a ctx ≤ TypedIR.eval b ctx <;> simp [h]',
        '',
        'private theorem fsa_of_not_decide_false {p : Prop} {i1 : Decidable p} {i3 : Decidable (@decide p i1 = false)}',
        '    (h : ¬@decide (@decide p i1 = false) i3 = true) : p :=',
        '  of_decide_eq_true (fsa_decide_true_of_not_decide_false h)',
        '',
        'private theorem decide_eq_true_elim (p : Prop) (d : Decidable p) : (@decide p d = true) ↔ p := by',
        '  cases d with',
        '  | isTrue hp => simp [decide, hp]',
        '  | isFalse hnp => simp [decide, hnp]',
        '',
        'private theorem decide_eq_false_elim (p : Prop) (d : Decidable p) : (@decide p d = false) ↔ ¬p := by',
        '  cases d with',
        '  | isTrue hp => simp [decide, hp]',
        '  | isFalse hnp => simp [decide, hnp]',
        '',
        'private theorem decide_eq_true_prop {p : Prop} {d : Decidable p} : (@decide p d = true) = p :=',
        '  propext (decide_eq_true_elim p d)',
        '',
        'private theorem decide_eq_false_prop {p : Prop} {d : Decidable p} : (@decide p d = false) = ¬p :=',
        '  propext (decide_eq_false_elim p d)',
        '',
        'private theorem eval_boolAnd_eq_true_r {a b : Expr .boolean} {ctx : Context}',
        '    (h : TypedIR.eval (Expr.boolAnd a b) ctx = true) :',
        '    TypedIR.eval a ctx = true ∧ TypedIR.eval b ctx = true :=',
        '  (Bool.and_eq_true _ _).mp h',
        '',
        'private theorem eval_intLe_eq_true_r {a b : Expr .integer} {ctx : Context}',
        '    (h : TypedIR.eval (Expr.intLe a b) ctx = true) :',
        '    TypedIR.eval a ctx ≤ TypedIR.eval b ctx :=',
        '  decide_eq_true_iff.mp h',
        '',
        'private theorem eval_intGe_eq_true_r {a b : Expr .integer} {ctx : Context}',
        '    (h : TypedIR.eval (Expr.intGe a b) ctx = true) :',
        '    TypedIR.eval b ctx ≤ TypedIR.eval a ctx :=',
        '  decide_eq_true_iff.mp h',
        '',
        'private theorem fsaConcatv_err_one (cap : Nat) (parts : List Bytes) :',
        '    fsaConcatv cap parts 1 = ([], 1) :=',
        '  fsaConcatv_err_prop cap parts 1 (by decide)',
        '',
        'private theorem option_match_ite {α β : Type} (p : Prop) [Decidable p] (a b : Option α) (f : α → Option β) :',
        '    (match (if p then a else b), f with | none, _ => none | some x, g => g x) =',
        '    if p then (match a, f with | none, _ => none | some x, g => g x)',
        '    else (match b, f with | none, _ => none | some x, g => g x) := by',
        '  by_cases hp : p <;> simp [hp]',
        '',
        'private theorem fsaSliceSub_snd_eq (cap : Nat) (bs : Bytes) (off cnt err : Int) :',
        '    (fsaSliceSub cap bs off cnt err).snd = if err ≠ FSA_OK then err else if bs.length > cap then FSA_ERR_BYTE_CAP else err := by',
        '  unfold fsaSliceSub; by_cases he : err ≠ FSA_OK <;> by_cases h : bs.length > cap <;> simp [he, h]',
        '',
        'private theorem fsaSliceSub_len_le_count (bs : Bytes) (off cnt : Nat) :',
        '    (byteSlice bs (Int.ofNat off) (Int.ofNat cnt)).length ≤ cnt := by',
        '  unfold byteSlice',
        '  have h1 : ¬ (Int.ofNat off < 0) := by change ¬ ((off : Int) < 0); omega',
        '  have h2 : ¬ (Int.ofNat cnt < 0) := by change ¬ ((cnt : Int) < 0); omega',
        '  simp only [h1, h2, ↓reduceIte, int_toNat_lit]',
        '  exact take_len_le _ cnt',
        '',
        'private theorem fsaAssignBvar_of_le (cap : Nat) (old src : Bytes) (h : src.length ≤ cap) :',
        '    fsaAssignBvar cap old src FSA_OK = (src, FSA_OK) :=',
        '  fsaAssignBvar_ok cap old src h',
        '',
        'private theorem fsaAssignBvar_zero_of_le (cap : Nat) (old src : Bytes) (h : src.length ≤ cap) :',
        '    fsaAssignBvar cap old src 0 = (src, 0) :=',
        '  fsaAssignBvar_ok cap old src h',
        '',
        'private theorem fsaSliceSub_zero_of_le (cap : Nat) (bs : Bytes) (off cnt : Int) (h : bs.length ≤ cap) :',
        '    fsaSliceSub cap bs off cnt 0 = (byteSlice bs off cnt, 0) :=',
        '  fsaSliceSub_of_le cap bs off cnt h',
        '',
        'private theorem fsaSliceSub_zero_eq_if (cap : Nat) (bs : Bytes) (off cnt : Int) :',
        '    fsaSliceSub cap bs off cnt 0 =',
        '    if bs.length ≤ cap then (byteSlice bs off cnt, 0) else ([], FSA_ERR_BYTE_CAP) := by',
        '  by_cases h : bs.length ≤ cap',
        '  · simp only [h, ↓reduceIte]; exact fsaSliceSub_eq_byteSlice cap bs off cnt h',
        '  · simp [h, fsaSliceSub, FSA_OK, show cap < bs.length by omega]',
        '',
        'private theorem fsaAssignBvar_zero_eq_if (cap : Nat) (old src : Bytes) :',
        '    fsaAssignBvar cap old src 0 =',
        '    if src.length ≤ cap then (src, 0) else (old, FSA_ERR_BYTE_CAP) := by',
        '  by_cases h : src.length ≤ cap',
        '  · simp only [h, ↓reduceIte]; exact fsaAssignBvar_ok cap old src h',
        '  · simp [h, fsaAssignBvar, FSA_OK, show cap < src.length by omega]',
        '',
        'private theorem fsaConcatv_zero_eq_if (cap : Nat) (parts : List Bytes) :',
        '    fsaConcatv cap parts 0 =',
        '    if parts.flatten.length ≤ cap then (parts.flatten, 0) else ([], FSA_ERR_BYTE_CAP) := by',
        '  by_cases h : parts.flatten.length ≤ cap',
        '  · simp only [h, ↓reduceIte]; exact fsaConcatv_ok cap parts h',
        '  · simp only [h, ↓reduceIte]; unfold fsaConcatv FSA_OK; simp only [ne_eq, not_true_eq_false, ↓reduceIte, show parts.flatten.length > cap by omega]',
        '',
        'private theorem fsaChecksum16v_zero_eq_if (cap : Nat) (parts : List Bytes) :',
        '    fsaChecksum16v cap parts 0 =',
        '    if parts.flatten.length ≤ cap then (ValueOps.checksum parts.flatten, 0) else (0, FSA_ERR_BYTE_CAP) := by',
        '  by_cases h : parts.flatten.length ≤ cap',
        '  · simp only [h, ↓reduceIte]; exact fsaChecksum16v_ok cap parts h',
        '  · simp only [h, ↓reduceIte]; unfold fsaChecksum16v FSA_OK; simp only [ne_eq, not_true_eq_false, ↓reduceIte, show parts.flatten.length > cap by omega]',
        '',
        'private theorem fsaPack8_len (x : Int) : (fsaPack8 x).length = 1 := rfl',
        'private theorem fsaPack16_len (x : Int) : (fsaPack16 x).length = 2 := rfl',
        'private theorem fsaPack32_len (x : Int) : (fsaPack32 x).length = 4 := rfl',
        '',
        'private theorem int_min_def (a b : Int) : min a b = if a ≤ b then a else b := rfl',
        'private theorem ite_le_true {α : Sort _} {a b : Nat} {t f : α} (h : a ≤ b) :',
        '    (if a ≤ b then t else f) = t := by simp [h]',
        'private theorem ite_int_le_true {α : Sort _} {a b : Int} {t f : α} (h : a ≤ b) :',
        '    (if a ≤ b then t else f) = t := by simp [h]',
        'private theorem ite_and_true_of {α : Sort _} {p q : Prop} [Decidable p] [Decidable q] {t f : α} (hp : p) (hq : q) :',
        '    (if p ∧ q then t else f) = t := by simp [hp, hq]',
        'private theorem inI64_ofNat_le (n : Nat) (h : n ≤ 65536) :',
        '    -9223372036854775808 ≤ Int.ofNat n ∧ Int.ofNat n ≤ 9223372036854775807 := by',
        '  simp only [Int.ofNat_eq_natCast]; omega',
        '',
        'private theorem fsaAssignBvar_nil (cap : Nat) (old : Bytes) :',
        '    fsaAssignBvar cap old [] 0 = ([], 0) :=',
        '  fsaAssignBvar_ok cap old [] (Nat.zero_le cap)',
        '',
        'private theorem fsaAssignBvar_nil_ok (cap : Nat) (old : Bytes) :',
        '    fsaAssignBvar cap old [] FSA_OK = ([], FSA_OK) :=',
        '  fsaAssignBvar_ok cap old [] (Nat.zero_le cap)',
        '',
        'private theorem fsa_not_of_decide_decide_true {p : Prop} {i1 : Decidable p} {i3 : Decidable (@decide p i1 = false)}',
        '    (h : @decide (@decide p i1 = false) i3 = true) : ¬p :=',
        '  of_decide_eq_false (of_decide_eq_true h)',
        '',
        'private theorem evalExtBucketAux_cons_miss (cfg : CExtRuntimeCfg) (cm : CExtModule)',
        '    (m : CExtMachine) (env : CExtEnv) (r : Nat) (rest : List Nat) (mi cnt : Int)',
        '    (hg : evalExtGuard cfg cm m env FSA_OK (cm.ruleGidx.getD r 0) = some (false, FSA_OK)) :',
        '    evalExtBucketAux cfg cm m env FSA_OK (r :: rest) mi cnt =',
        '    evalExtBucketAux cfg cm m env FSA_OK rest mi cnt := by',
        '  conv => lhs; unfold evalExtBucketAux',
        '  dsimp only; rw [hg]; simp [FSA_OK]',
        '',
        'private theorem evalExtBucketAux_cons_hit_strict (cfg : CExtRuntimeCfg) (cm : CExtModule)',
        '    (m : CExtMachine) (env : CExtEnv) (r : Nat) (rest : List Nat) (mi cnt : Int)',
        '    (hcc : cfg.checkConflicts = true)',
        '    (hg : evalExtGuard cfg cm m env FSA_OK (cm.ruleGidx.getD r 0) = some (true, FSA_OK)) :',
        '    evalExtBucketAux cfg cm m env FSA_OK (r :: rest) mi cnt =',
        '    evalExtBucketAux cfg cm m env FSA_OK rest (Int.ofNat r) (cnt + 1) := by',
        '  conv => lhs; unfold evalExtBucketAux',
        '  dsimp only; rw [hg]; simp [hcc, FSA_OK]',
        '',
        'private theorem evalExtBucketAux_cons_hit_fast (cfg : CExtRuntimeCfg) (cm : CExtModule)',
        '    (m : CExtMachine) (env : CExtEnv) (r : Nat) (rest : List Nat) (mi cnt : Int)',
        '    (hcc : cfg.checkConflicts = false)',
        '    (hg : evalExtGuard cfg cm m env FSA_OK (cm.ruleGidx.getD r 0) = some (true, FSA_OK)) :',
        '    evalExtBucketAux cfg cm m env FSA_OK (r :: rest) mi cnt = some (Int.ofNat r, cnt, FSA_OK) := by',
        '  conv => lhs; unfold evalExtBucketAux',
        '  dsimp only; rw [hg]; simp [hcc, FSA_OK]',
        '',
        'private theorem field_matches_bytes (bs : Bytes) (s : Nat) :',
        '    fieldMatchesIR (CExtVal.bytes bs) ⟨s, .octets, bs⟩ := rfl',
        '',
        'private theorem field_matches_int (v : Int) (s : Nat) :',
        '    fieldMatchesIR (CExtVal.int v) ⟨s, .integer, v⟩ := rfl',
        '',
        'private theorem field_matches_bool (b : Bool) (s : Nat) :',
        '    fieldMatchesIR (CExtVal.int (if b then 1 else 0)) ⟨s, .boolean, b⟩ := rfl',
        '',
        'private theorem field_matches_seq (sv : ValueOps.Seq32) (s : Nat) :',
        '    fieldMatchesIR (CExtVal.int (Int.ofNat sv.val)) ⟨s, .sequence, sv⟩ := rfl',
        '',
        'def emitsMatchIR (ces : List CEmit) (ies : List TypedMachine.Message) : Prop :=',
        '  ces.length = ies.length ∧ ∀ i, i < ces.length →',
        '    match ces[i]?, ies[i]? with',
        '    | some c, some m => emitMatchesIR c m',
        '    | _, _ => False',
        '',
        'private theorem emitsMatchIR_nil : emitsMatchIR [] [] := ⟨rfl, fun _ h => by simp at h⟩',
        '',
        'private theorem emitsMatchIR_singleton (c : CEmit) (m : TypedMachine.Message)',
        '    (h : emitMatchesIR c m) : emitsMatchIR [c] [m] := by',
        '  refine ⟨rfl, fun i hi => ?_⟩',
        '  have : i = 0 := by simp at hi; exact hi',
        '  subst this; exact h',
        '',
        'private theorem emitsMatchIR_cons {c : CEmit} {m : TypedMachine.Message}',
        '    {cs : List CEmit} {ms : List TypedMachine.Message}',
        '    (hh : emitMatchesIR c m) (ht : emitsMatchIR cs ms) : emitsMatchIR (c :: cs) (m :: ms) := by',
        '  refine ⟨by simp [ht.1], fun i hi => ?_⟩',
        '  cases i with',
        '  | zero => exact hh',
        '  | succ k => exact ht.2 k (by simp at hi; omega)',
        '',
        'private theorem emitsMatchIR_append {c1 c2 : List CEmit} {i1 i2 : List TypedMachine.Message}',
        '    (h1 : emitsMatchIR c1 i1) (h2 : emitsMatchIR c2 i2) : emitsMatchIR (c1 ++ c2) (i1 ++ i2) := by',
        '  refine ⟨by simp [h1.1, h2.1], fun idx hidx => ?_⟩',
        '  by_cases hlt : idx < c1.length',
        '  · have hlt_i : idx < i1.length := by rw [← h1.1]; exact hlt',
        '    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt_i]',
        '    exact h1.2 idx hlt',
        '  · have hge : c1.length ≤ idx := Nat.le_of_not_lt hlt',
        '    have hge_i : i1.length ≤ idx := by rw [← h1.1]; exact hge',
        '    rw [List.getElem?_append_right hge, List.getElem?_append_right hge_i]',
        '    have hidx2 : idx - c1.length < c2.length := by simp only [List.length_append] at hidx; omega',
        '    rw [show idx - i1.length = idx - c1.length by rw [h1.1]]',
        '    exact h2.2 (idx - c1.length) hidx2',
        '',
        'private theorem emitsMatchIR_eq {c1 c2 : List CEmit} {ies : List TypedMachine.Message}',
        '    (h1 : emitsMatchIR c1 ies) (h2 : emitsMatchIR c2 ies) : c1 = c2 := by',
        '  apply List.ext_getElem (h1.1.trans h2.1.symm)',
        '  intro i hi1 hi2',
        '  have hm1 := h1.2 i hi1',
        '  have hm2 := h2.2 i hi2',
        '  have hi_i : i < ies.length := by rw [← h1.1]; exact hi1',
        '  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi_i] at hm1',
        '  rw [List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hi_i] at hm2',
        '  dsimp only at hm1 hm2',
        '  rcases hm1 with ⟨hn1, hfl1, hf1⟩',
        '  rcases hm2 with ⟨hn2, hfl2, hf2⟩',
        '  have hname : c1[i].msgId = c2[i].msgId := hn1.trans hn2.symm',
        '  have hflds : c1[i].fields = c2[i].fields := by',
        '    apply List.ext_getElem (hfl1.trans hfl2.symm)',
        '    intro j hj1 hj2',
        '    have hfj1 := hf1 j hj1',
        '    have hfj2 := hf2 j hj2',
        '    have hj_i : j < ies[i].fields.length := by rw [← hfl1]; exact hj1',
        '    rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj_i] at hfj1',
        '    rw [List.getElem?_eq_getElem hj2, List.getElem?_eq_getElem hj_i] at hfj2',
        '    dsimp only at hfj1 hfj2',
        '    cases hc1 : c1[i].fields[j] <;> cases hc2 : c2[i].fields[j] <;> cases hi_f : ies[i].fields[j]',
        '    all_goals simp only [hc1, hc2, hi_f, fieldMatchesIR] at hfj1 hfj2',
        '    all_goals first | exact False.elim hfj1 | exact False.elim hfj2 | (rename_i a1 a2 slot k v; cases k <;> simp at hfj1 hfj2 <;> simp_all)',
        '  cases hce1 : c1[i] with | mk id1 fs1 =>',
        '  cases hce2 : c2[i] with | mk id2 fs2 =>',
        '  simp only [hce1, hce2] at hname hflds',
        '  rw [hname, hflds]',
        '',
        'private theorem work_preserves_now (acts : List TypedMachine.Action) (s s\' : Snapshot)',
        '    (fields : TypedIR.Values) (out out\' : List TypedMachine.Message)',
        '    (h : TypedMachine.work acts s fields out = .ok (s\', out\')) : s\'.now = s.now := by',
        '  induction acts generalizing s out with',
        '  | nil => simp [TypedMachine.work] at h; rw [← h.1]',
        '  | cons a rest ih =>',
        '    cases a with',
        '    | assign k sl e =>',
        '      simp only [TypedMachine.work] at h',
        '      have h1 := ih _ _ h',
        '      exact h1',
        '    | emit nm fes =>',
        '      simp only [TypedMachine.work] at h',
        '      exact ih _ _ h',
        '    | cancel ti =>',
        '      simp only [TypedMachine.work] at h',
        '      have h1 := ih _ _ h',
        '      simpa [cancelTimer] using h1',
        '    | arm ti de =>',
        '      simp only [TypedMachine.work] at h',
        '      cases ha : armTimer s ti (TypedMachine.eval s fields de) with',
        '      | error _ => simp [ha] at h',
        '      | ok sa =>',
        '        simp only [ha] at h',
        '        have h1 := ih sa out h',
        '        unfold armTimer at ha',
        '        split at ha',
        '        · simp at ha',
        '        · injection ha with hseq; subst hseq; simpa using h1',
        '',
        'private theorem invariantsHold_of_fire_ok (model : TypedMachine.Model) (s : Snapshot)',
        '    (ev : Nat) (fields : TypedIR.Values) (firing : Option Nat) (t : TypedMachine.Transition)',
        '    (h : TypedMachine.fire model s ev fields firing = .ok t) :',
        '    invariantsHold model t.after = true :=',
        '  TypedMachine.fire_invariant model s ev fields firing t h',
        '',
        'private theorem runRule_of_work_ok (model : TypedMachine.Model) (s : Snapshot) (r : TypedMachine.Rule)',
        '    (fields : TypedIR.Values) (ev : Nat) (firing : Option Nat) (snap : Snapshot) (em : List TypedMachine.Message)',
        '    (hw : TypedMachine.work r.actions (withoutFiring s firing) fields [] = .ok (snap, em))',
        '    (hi : invariantsHold model { snap with state := r.target } = true) :',
        '    runRule model s r fields ev firing = .ok { after := { snap with state := r.target }, rule := r.id, event := ev, fields := fields, emitted := em } := by',
        '  unfold runRule; rw [hw]; simp [hi]',
        '',
        'private theorem work_preserves_declaredTimers (acts : List TypedMachine.Action) (s s\' : Snapshot)',
        '    (fields : TypedIR.Values) (out out\' : List TypedMachine.Message)',
        '    (harms : ∀ a ∈ acts, match a with | .arm ti _ => ti ∈ Approved.declaredTimers | _ => True)',
        '    (hdecl : ∀ te ∈ s.timers, te.timer ∈ Approved.declaredTimers)',
        '    (hw : TypedMachine.work acts s fields out = .ok (s\', out\')) :',
        '    ∀ te ∈ s\'.timers, te.timer ∈ Approved.declaredTimers := by',
        '  induction acts generalizing s out with',
        '  | nil =>',
        '    simp only [TypedMachine.work, Except.ok.injEq, Prod.mk.injEq] at hw',
        '    rcases hw with ⟨rfl, _⟩; exact hdecl',
        '  | cons a rest ih =>',
        '    have ha := harms a (by simp)',
        '    have hr : ∀ x ∈ rest, match x with | .arm ti _ => ti ∈ Approved.declaredTimers | _ => True :=',
        '      fun x hx => harms x (by simp [hx])',
        '    cases a with',
        '    | assign k sl e =>',
        '      exact ih { s with values := setValue k sl (TypedMachine.eval s fields e) s.values } out hr hdecl hw',
        '    | emit nm fes =>',
        '      exact ih s _ hr hdecl hw',
        '    | cancel ti =>',
        '      refine ih (cancelTimer s ti) out hr (fun te hte => hdecl te (List.mem_filter.mp hte).1) hw',
        '    | arm ti de =>',
        '      simp only [TypedMachine.work] at hw',
        '      cases ha_eq : armTimer s ti (TypedMachine.eval s fields de) with',
        '      | error _ => simp [ha_eq] at hw',
        '      | ok sa =>',
        '        simp only [ha_eq] at hw',
        '        have hsa : ∀ te ∈ sa.timers, te.timer ∈ Approved.declaredTimers := by',
        '          unfold armTimer at ha_eq; split at ha_eq',
        '          · simp at ha_eq',
        '          · injection ha_eq with hs; subst hs',
        '            intro te hte',
        '            rcases List.mem_append.mp hte with hold | hnew',
        '            · exact hdecl te (List.mem_filter.mp hold).1',
        '            · rw [List.mem_singleton.mp hnew]; exact ha',
        '        exact ih sa out hr hsa hw',
        '',
        'private theorem admitted_of_runRule_ok (s : Snapshot) (r : TypedMachine.Rule)',
        '    (fields : TypedIR.Values) (ev : Nat) (firing : Option Nat) (t : TypedMachine.Transition)',
        '    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
        '    (hwt : FormalSpecAgent.TimerRank.WellTimed (withoutFiring s firing))',
        '    (hr : r ∈ Approved.model.rules)',
        '    (hrun : runRule Approved.model s r fields ev firing = .ok t) :',
        '    Admitted Approved.model Approved.declaredStates Approved.declaredTimers t.after := by',
        '  have hinv := TypedMachine.runRule_invariant Approved.model s r fields ev firing t hrun',
        '  have hsum := FormalSpecAgent.TimerProgress.runRule_summary Approved.model s r fields ev firing t hrun',
        '  have hwt_after := hsum.2.1 hwt',
        '  have hst_mem : r.target ∈ Approved.declaredStates := by',
        f'    simp only [Approved.model, List.mem_cons, List.not_mem_nil, or_false] at hr',
        f'    rcases hr with ' + ' | '.join('rfl' for _ in range(len(rules))) + f' <;> simp [Approved.declaredStates, {", ".join(f"Approved.rule_{k}" for k in range(len(rules)))}]',
        '  have harms : ∀ a ∈ r.actions, match a with | .arm ti _ => ti ∈ Approved.declaredTimers | _ => True := by',
        f'    simp only [Approved.model, List.mem_cons, List.not_mem_nil, or_false] at hr',
        f'    rcases hr with ' + ' | '.join('rfl' for _ in range(len(rules))) + f' <;> simp [Approved.declaredTimers, {", ".join(f"Approved.rule_{k}" for k in range(len(rules)))}]',
        '  unfold runRule at hrun',
        '  cases hw : TypedMachine.work r.actions (withoutFiring s firing) fields [] with',
        '  | error _ => simp [hw] at hrun',
        '  | ok p =>',
        '    simp only [hw] at hrun',
        '    split at hrun',
        '    · injection hrun with ht; subst ht',
        '      have hdecl0 : ∀ te ∈ (withoutFiring s firing).timers, te.timer ∈ Approved.declaredTimers := by',
        '        cases firing with',
        '        | none => exact hadm.timers',
        '        | some ti => intro te hte; exact hadm.timers te (List.mem_filter.mp hte).1',
        '      exact ⟨hinv, hst_mem, work_preserves_declaredTimers r.actions _ p.1 fields [] p.2 harms hdecl0 hw, hwt_after⟩',
        '    · simp at hrun',
        '',
        'private theorem admitted_of_fire_ok_parts (s : Snapshot) (ev : Nat) (fields : TypedIR.Values) (firing : Option Nat) (t : TypedMachine.Transition)',
        '    (hstate : s.state ∈ Approved.declaredStates)',
        '    (htimers : ∀ te ∈ s.timers, te.timer ∈ Approved.declaredTimers)',
        '    (hwt : FormalSpecAgent.TimerRank.WellTimed (withoutFiring s firing))',
        '    (hf : fire Approved.model s ev fields firing = .ok t) :',
        '    Admitted Approved.model Approved.declaredStates Approved.declaredTimers t.after := by',
        '  unfold fire at hf',
        '  cases hen : enabled Approved.model s ev fields with',
        '  | nil => simp [hen] at hf',
        '  | cons r rest =>',
        '    cases rest with',
        '    | nil =>',
        '      simp only [hen] at hf',
        '      have hr : r ∈ Approved.model.rules := (List.mem_filter.mp (by simp [hen] : r ∈ enabled Approved.model s ev fields)).1',
        '      have hinv := TypedMachine.runRule_invariant Approved.model s r fields ev firing t hf',
        '      have hsum := FormalSpecAgent.TimerProgress.runRule_summary Approved.model s r fields ev firing t hf',
        '      have hwt_after := hsum.2.1 hwt',
        '      have hst_mem : r.target ∈ Approved.declaredStates := by',
        f'        simp only [Approved.model, List.mem_cons, List.not_mem_nil, or_false] at hr',
        f'        rcases hr with ' + ' | '.join('rfl' for _ in range(len(rules))) + f' <;> simp [Approved.declaredStates, {", ".join(f"Approved.rule_{k}" for k in range(len(rules)))}]',
        '      have harms : ∀ a ∈ r.actions, match a with | .arm ti _ => ti ∈ Approved.declaredTimers | _ => True := by',
        f'        simp only [Approved.model, List.mem_cons, List.not_mem_nil, or_false] at hr',
        f'        rcases hr with ' + ' | '.join('rfl' for _ in range(len(rules))) + f' <;> simp [Approved.declaredTimers, {", ".join(f"Approved.rule_{k}" for k in range(len(rules)))}]',
        '      unfold runRule at hf',
        '      cases hw : TypedMachine.work r.actions (withoutFiring s firing) fields [] with',
        '      | error _ => simp [hw] at hf',
        '      | ok p =>',
        '        simp only [hw] at hf',
        '        split at hf',
        '        · injection hf with ht; subst ht',
        '          have hdecl0 : ∀ te ∈ (withoutFiring s firing).timers, te.timer ∈ Approved.declaredTimers := by',
        '            cases firing with',
        '            | none => exact htimers',
        '            | some ti => intro te hte; exact htimers te (List.mem_filter.mp hte).1',
        '          exact ⟨hinv, hst_mem, work_preserves_declaredTimers r.actions _ p.1 fields [] p.2 harms hdecl0 hw, hwt_after⟩',
        '        · simp at hf',
        '    | cons _ _ => simp [hen] at hf',
        '',
        'private theorem filter_ne_nodup {ts : List TimerEntry} {ti : Nat}',
        '    (hnd : (ts.map TimerEntry.timer).Nodup) :',
        '    ((ts.filter (fun te => te.timer != ti)).map TimerEntry.timer).Nodup := by',
        '  induction ts with',
        '  | nil => simp',
        '  | cons hd tl ih =>',
        '    simp only [List.map_cons, List.nodup_cons] at hnd',
        '    simp only [List.filter_cons]',
        '    split',
        '    · simp only [List.map_cons, List.nodup_cons]',
        '      refine ⟨?_, ih hnd.2⟩',
        '      intro hmem',
        '      apply hnd.1',
        '      rcases List.mem_map.mp hmem with ⟨te, hte, hteq⟩',
        '      exact List.mem_map.mpr ⟨te, (List.mem_filter.mp hte).1, hteq⟩',
        '    · exact ih hnd.2',
        '',
        'private theorem filter_append_nodup {ts : List TimerEntry} {ti : Nat} {due : Int}',
        '    (hnd : (ts.map TimerEntry.timer).Nodup) :',
        '    (((ts.filter (fun te => te.timer != ti)) ++ ([{ timer := ti, due := due }] : List TimerEntry)).map TimerEntry.timer).Nodup := by',
        '  rw [List.map_append, List.map_singleton]',
        '  apply List.nodup_append.mpr',
        '  refine ⟨filter_ne_nodup hnd, by simp, ?_⟩',
        '  intro x hx y hy',
        '  simp only [List.mem_singleton] at hy; rw [hy]',
        '  rcases List.mem_map.mp hx with ⟨te, hte, hteq⟩',
        '  have hne : (te.timer != ti) = true := (List.mem_filter.mp hte).2',
        '  intro heq; rw [heq] at hteq; simp [hteq] at hne',
        '',
        f'def cToIrTimerM : Nat → Nat := {c_to_ir_lean}',
        f'def irToCTimerM : Nat → Nat := {ir_to_c_lean}',
        '',
        f'private theorem timer_bij1 : ∀ i, i < {num_timers} → cToIrTimerM i < {num_timers} ∧ irToCTimerM (cToIrTimerM i) = i := by',
        f'  intro i hi' + ('; omega' if num_timers == 0 else '\n  have hc : ' + ' ∨ '.join(f'i = {k}' for k in range(num_timers)) + ' := by omega\n  rcases hc with ' + ' | '.join('rfl' for _ in range(num_timers)) + '\n  all_goals decide'),
        '',
        f'private theorem timer_bij2 : ∀ j, j < {num_timers} → irToCTimerM j < {num_timers} ∧ cToIrTimerM (irToCTimerM j) = j := by',
        f'  intro j hj' + ('; omega' if num_timers == 0 else '\n  have hc : ' + ' ∨ '.join(f'j = {k}' for k in range(num_timers)) + ' := by omega\n  rcases hc with ' + ' | '.join('rfl' for _ in range(num_timers)) + '\n  all_goals decide'),
        '',
        f'def ExtTimedStateRelM (c : CExtMachine) (s : Snapshot) : Prop :=',
        f'  c.state = s.state ∧',
        f'  c.nowMs = s.now ∧',
        f'  inI64 c.nowMs ∧',
        f'  ({sv_clauses}) ∧',
        f'  ({bv_clauses}) ∧',
        f'  (s.timers.map TimerEntry.timer).Nodup ∧',
        f'  (∀ te ∈ s.timers, te.timer < {num_timers} ∧ c.active (irToCTimerM te.timer) = true ∧ c.due (irToCTimerM te.timer) = te.due ∧ inI64 (c.due (irToCTimerM te.timer))) ∧',
        f'  (∀ i, i < {num_timers} → c.active i = true → ∃ te ∈ s.timers, te.timer = cToIrTimerM i ∧ te.due = c.due i ∧ inI64 (c.due i))',
        '',
        'private theorem rel_set_now (c : CExtMachine) (s : Snapshot) (t : Int)',
        '    (hrel : ExtTimedStateRelM c s) (ht : inI64 t) :',
        '    ExtTimedStateRelM { c with nowMs := t } { s with now := t } := by',
        '  refine ⟨hrel.1, rfl, ht, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2⟩',
        '',
        'private theorem rel_cancel_timer (c : CExtMachine) (s : Snapshot) (ci : Nat)',
        f'    (hrel : ExtTimedStateRelM c s) (hci : ci < {num_timers}) :',
        '    ExtTimedStateRelM (setExtActive c ci false) (cancelTimer s (cToIrTimerM ci)) := by',
        '  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, filter_ne_nodup hrel.2.2.2.2.2.1, ?_, ?_⟩',
        '  · intro te hte',
        '    have ⟨hmem, hne⟩ := List.mem_filter.mp hte',
        '    have hneq_ir : te.timer ≠ cToIrTimerM ci := by simpa using hne',
        '    have hr := hrel.2.2.2.2.2.2.1 te hmem',
        '    have hneq_c : irToCTimerM te.timer ≠ ci := by',
        '      intro h; apply hneq_ir; have := congrArg cToIrTimerM h; rwa [(timer_bij2 te.timer hr.1).2] at this',
        '    exact ⟨hr.1, by simp [setExtActive, hneq_c, hr.2.1], hr.2.2.1, hr.2.2.2⟩',
        '  · intro i hi hact',
        '    have hneq_c : i ≠ ci := by intro h; subst h; simp [setExtActive] at hact',
        '    simp [setExtActive, hneq_c] at hact',
        '    rcases hrel.2.2.2.2.2.2.2 i hi hact with ⟨te, hmem, hteq, hdue, hi64⟩',
        '    have hneq_ir : cToIrTimerM i ≠ cToIrTimerM ci := by',
        '      intro h; apply hneq_c; have := congrArg irToCTimerM h; rwa [(timer_bij1 i hi).2, (timer_bij1 ci hci).2] at this',
        '    refine ⟨te, List.mem_filter.mpr ⟨hmem, by simpa [hteq] using hneq_ir⟩, hteq, hdue, hi64⟩',
        '',
        'private theorem rel_arm_timer (c : CExtMachine) (s : Snapshot) (ci : Nat) (delay : Int)',
        f'    (hrel : ExtTimedStateRelM c s) (hci : ci < {num_timers})',
        '    (hpos : 0 < delay) (hsum : inI64 (c.nowMs + delay)) :',
        '    ExtTimedStateRelM (setExtTimer c ci true (c.nowMs + delay))',
        '      { s with timers := s.timers.filter (fun te => te.timer != cToIrTimerM ci) ++ [{ timer := cToIrTimerM ci, due := s.now + delay }] } := by',
        '  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, filter_append_nodup hrel.2.2.2.2.2.1, ?_, ?_⟩',
        '  · intro te hte',
        '    rcases List.mem_append.mp hte with hf | hs',
        '    · have ⟨hmem, hne⟩ := List.mem_filter.mp hf',
        '      have hneq_ir : te.timer ≠ cToIrTimerM ci := by simpa using hne',
        '      have hr := hrel.2.2.2.2.2.2.1 te hmem',
        '      have hneq_c : irToCTimerM te.timer ≠ ci := by',
        '        intro h; apply hneq_ir; have := congrArg cToIrTimerM h; rwa [(timer_bij2 te.timer hr.1).2] at this',
        '      exact ⟨hr.1, by simp [setExtTimer, hneq_c, hr.2.1], by simp [setExtTimer, hneq_c, hr.2.2.1], by simp [setExtTimer, hneq_c, hr.2.2.2]⟩',
        '    · simp only [List.mem_singleton] at hs; subst hs',
        '      have hbi := timer_bij1 ci hci',
        '      exact ⟨hbi.1, by simp [setExtTimer, hbi.2], by simp [setExtTimer, hbi.2, hrel.2.1], by simp [setExtTimer, hbi.2, hsum]⟩',
        '  · intro i hi hact',
        '    by_cases heq : i = ci',
        '    · subst heq',
        '      exact ⟨{ timer := cToIrTimerM i, due := s.now + delay }, List.mem_append_right _ (List.mem_singleton_self _), rfl, by simp [setExtTimer, hrel.2.1], by simp [setExtTimer, hsum]⟩',
        '    · simp [setExtTimer, heq] at hact',
        '      rcases hrel.2.2.2.2.2.2.2 i hi hact with ⟨te, hmem, hteq, hdue, hi64⟩',
        '      have hneq_ir : cToIrTimerM i ≠ cToIrTimerM ci := by',
        '        intro h; apply heq; have := congrArg irToCTimerM h; rwa [(timer_bij1 i hi).2, (timer_bij1 ci hci).2] at this',
        '      refine ⟨te, List.mem_append_left _ (List.mem_filter.mpr ⟨hmem, by simpa [hteq] using hneq_ir⟩), hteq, by simp [setExtTimer, heq, hdue], by simp [setExtTimer, heq, hi64]⟩',
        '',
        'private theorem cancel_timer_preserves_wellTimed (s : Snapshot) (ti : Nat) (hw : WellTimed s) :',
        '    WellTimed (cancelTimer s ti) := TimerProgress.cancel_timed s ti hw',
        '',
        'private theorem arm_timer_preserves_wellTimed (s : Snapshot) (ti : Nat) (delay : Int)',
        '    (hw : WellTimed s) (hpos : 0 < delay) :',
        '    WellTimed { s with timers := s.timers.filter (fun te => te.timer != ti) ++ [{ timer := ti, due := s.now + delay }] } := by',
        '  apply (wellTimed_iff _).mpr',
        '  intro te hte',
        '  rcases List.mem_append.mp hte with hf | hs',
        '  · exact (wellTimed_iff _).mp hw te (List.mem_filter.mp hf).1',
        "  · simp only [List.mem_singleton] at hs; subst hs; dsimp only; omega",
        '',
        'private theorem rel_implies_active_timers (c : CExtMachine) (s : Snapshot) (hrel : ExtTimedStateRelM c s) :',
        f'    ∀ ti, ti < {num_timers} → (cToIrTimerM ti ∈ s.timers.map TimerEntry.timer ↔ c.active ti = true) := by',
        '  intro ti hti',
        '  constructor',
        '  · intro hm; rcases List.mem_map.mp hm with ⟨te, hte, hteq⟩',
        '    have hbi := timer_bij1 ti hti',
        '    have hact := (hrel.2.2.2.2.2.2.1 te hte).2.1',
        '    rwa [hteq, hbi.2] at hact',
        '  · intro hact; rcases hrel.2.2.2.2.2.2.2 ti hti hact with ⟨te, hte, hteq, _, _⟩',
        '    exact List.mem_map.mpr ⟨te, hte, hteq⟩',
        '',
        'private theorem emitsMatchIR_append_single {ces : List CEmit} {ies : List TypedMachine.Message}',
        '    {ce : CEmit} {ie : TypedMachine.Message}',
        '    (h1 : emitsMatchIR ces ies) (h2 : emitMatchesIR ce ie) :',
        '    emitsMatchIR (ces ++ [ce]) (ies ++ [ie]) := by',
        '  refine ⟨by simp [h1.1], fun i hi => ?_⟩',
        '  simp only [List.length_append, List.length_singleton] at hi',
        '  by_cases hlt : i < ces.length',
        '  · have hlt\' : i < ies.length := by rw [← h1.1]; exact hlt',
        '    simp only [List.getElem?_append_left hlt, List.getElem?_append_left hlt\']',
        '    exact h1.2 i hlt',
        '  · have heq : i = ces.length := by omega',
        '    subst heq',
        '    have h1l := h1.1',
        '    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,',
        '               List.getElem?_append_right (by omega : ies.length ≤ ces.length),',
        '               show ces.length - ies.length = 0 by omega,',
        '               List.getElem?_cons_zero]',
        '    exact h2',
        '',
        'private theorem ls_assign_svar_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {slot : Nat} {irKind : TypedIR.Kind} {irSlot : Nat}',
        '    {cRhs : CExtIExpr} {irRhs : TypedIR.Expr irKind}',
        '    {v : Int} {irV : TypedIR.Value irKind}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hc : evalExtI cfg cm.byteCap c env FSA_OK cRhs = some (v, FSA_OK))',
        '    (hir : TypedMachine.eval s fields irRhs = irV)',
        '    (hrel\' : ExtTimedStateRelM (setExtSVar c slot v) { s with values := setValue irKind irSlot irV s.values })',
        '    (hcont : ∀ c\' s\', ExtTimedStateRelM c\' s\' → s\'.now = s.now →',
        '        c\'.state = c.state → c\'.nowMs = c.nowMs →',
        '        c\'.svars slot = v →',
        '        (∀ j, j ≠ slot → c\'.svars j = c.svars j) →',
        '        (∀ j, c\'.bvars j = c.bvars j) →',
        '        (∀ j, c\'.active j = c.active j) →',
        '        (∀ j, c\'.due j = c.due j) →',
        '        ∃ cf emf sf iemf,',
        '          evalExtStmts cfg cm c\' env em FSA_OK restC = some (cf, emf, FSA_OK) ∧',
        '          TypedMachine.work restIR s\' fields iem = .ok (sf, iemf) ∧',
        '          P cf emf sf iemf) :',
        '    ∃ cf emf sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.assignSVar slot cRhs :: restC) = some (cf, emf, FSA_OK) ∧',
        '      TypedMachine.work (.assign irKind irSlot irRhs :: restIR) s fields iem = .ok (sf, iemf) ∧',
        '      P cf emf sf iemf := by',
        '  unfold evalExtStmts; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '  dsimp only [TypedMachine.work]; rw [hir]',
        '  exact hcont (setExtSVar c slot v) { s with values := setValue irKind irSlot irV s.values }',
        '    hrel\' rfl rfl rfl (by simp [setExtSVar]) (fun j hj => by simp [setExtSVar, hj])',
        '    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)',
        '',
        'private theorem ls_cancel_timer_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {ti : Nat} {irTi : Nat}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hrel\' : ExtTimedStateRelM (setExtActive c ti false) (cancelTimer s irTi))',
        '    (hcont : ∀ c\' s\', ExtTimedStateRelM c\' s\' → s\'.now = s.now →',
        '        c\'.state = c.state → c\'.nowMs = c.nowMs →',
        '        (∀ j, c\'.svars j = c.svars j) →',
        '        (∀ j, c\'.bvars j = c.bvars j) →',
        '        ∃ cf emf sf iemf,',
        '          evalExtStmts cfg cm c\' env em FSA_OK restC = some (cf, emf, FSA_OK) ∧',
        '          TypedMachine.work restIR s\' fields iem = .ok (sf, iemf) ∧',
        '          P cf emf sf iemf) :',
        '    ∃ cf emf sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.cancelTimer ti :: restC) = some (cf, emf, FSA_OK) ∧',
        '      TypedMachine.work (.cancel irTi :: restIR) s fields iem = .ok (sf, iemf) ∧',
        '      P cf emf sf iemf := by',
        '  unfold evalExtStmts; dsimp only [TypedMachine.work]',
        '  exact hcont (setExtActive c ti false) (cancelTimer s irTi)',
        '    hrel\' (by simp [cancelTimer]) rfl rfl (fun _ => rfl) (fun _ => rfl)',
        '',
        'private theorem ls_assign_bvar_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {slot : Nat} {irSlot : Nat}',
        '    {cRhs : CExtBExpr} {irRhs : TypedIR.Expr .octets}',
        '    {bs : Bytes}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hc : evalExtB cfg cm.byteCap c env FSA_OK cRhs = some (bs, FSA_OK))',
        '    (hcap : bs.length ≤ cm.bvarCaps.getD slot 0)',
        '    (hir : TypedMachine.eval s fields irRhs = bs)',
        '    (hrel\' : ExtTimedStateRelM (setExtBVar c slot bs) { s with values := setValue .octets irSlot bs s.values })',
        '    (hcont : ∀ c\' s\', ExtTimedStateRelM c\' s\' → s\'.now = s.now →',
        '        c\'.state = c.state → c\'.nowMs = c.nowMs →',
        '        (∀ j, c\'.svars j = c.svars j) →',
        '        (∀ j, j ≠ slot → c\'.bvars j = c.bvars j) →',
        '        c\'.bvars slot = bs →',
        '        (∀ j, c\'.active j = c.active j) →',
        '        (∀ j, c\'.due j = c.due j) →',
        '        ∃ cf emf sf iemf,',
        '          evalExtStmts cfg cm c\' env em FSA_OK restC = some (cf, emf, FSA_OK) ∧',
        '          TypedMachine.work restIR s\' fields iem = .ok (sf, iemf) ∧',
        '          P cf emf sf iemf) :',
        '    ∃ cf emf sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.assignBVar slot cRhs :: restC) = some (cf, emf, FSA_OK) ∧',
        '      TypedMachine.work (.assign .octets irSlot irRhs :: restIR) s fields iem = .ok (sf, iemf) ∧',
        '      P cf emf sf iemf := by',
        '  unfold evalExtStmts; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaAssignBvar_ok _ _ _ hcap]',
        '  dsimp only [TypedMachine.work]; rw [hir]',
        '  exact hcont (setExtBVar c slot bs) { s with values := setValue .octets irSlot bs s.values }',
        '    hrel\' rfl rfl rfl (fun _ => rfl) (fun j hj => by simp [setExtBVar, hj])',
        '    (by simp [setExtBVar]) (fun _ => rfl) (fun _ => rfl)',
        '',
        'private theorem ls_let_int_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {id : Nat} {cRhs : CExtIExpr} {v : Int}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hc : evalExtI cfg cm.byteCap c env FSA_OK cRhs = some (v, FSA_OK))',
        '    (hcont : ∀ env\', env\'.locInt id = v → env\'.evInt = env.evInt → env\'.evBytes = env.evBytes → (∀ j, j ≠ id → env\'.locInt j = env.locInt j) → env\'.locBytes = env.locBytes →',
        '        ∃ cf emf sf iemf,',
        '          evalExtStmts cfg cm c env\' em FSA_OK restC = some (cf, emf, FSA_OK) ∧',
        '          TypedMachine.work restIR s fields iem = .ok (sf, iemf) ∧',
        '          P cf emf sf iemf) :',
        '    ∃ cf emf sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.letInt id cRhs :: restC) = some (cf, emf, FSA_OK) ∧',
        '      TypedMachine.work restIR s fields iem = .ok (sf, iemf) ∧',
        '      P cf emf sf iemf := by',
        '  unfold evalExtStmts; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '  exact hcont (setLocInt env id v) (by simp [setLocInt]) rfl rfl (fun j hj => by simp [setLocInt, hj]) rfl',
        '',
        'private theorem ls_let_bytes_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {id : Nat} {cRhs : CExtBExpr} {bs : Bytes}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hc : evalExtB cfg cm.byteCap c env FSA_OK cRhs = some (bs, FSA_OK))',
        '    (hcont : ∀ env\', env\'.locBytes id = bs → env\'.evInt = env.evInt → env\'.evBytes = env.evBytes → env\'.locInt = env.locInt → (∀ j, j ≠ id → env\'.locBytes j = env.locBytes j) →',
        '        ∃ cf emf sf iemf,',
        '          evalExtStmts cfg cm c env\' em FSA_OK restC = some (cf, emf, FSA_OK) ∧',
        '          TypedMachine.work restIR s fields iem = .ok (sf, iemf) ∧',
        '          P cf emf sf iemf) :',
        '    ∃ cf emf sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.letBytes id cRhs :: restC) = some (cf, emf, FSA_OK) ∧',
        '      TypedMachine.work restIR s fields iem = .ok (sf, iemf) ∧',
        '      P cf emf sf iemf := by',
        '  unfold evalExtStmts; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '  exact hcont (setLocBytes env id bs) (by simp [setLocBytes]) rfl rfl rfl (fun j hj => by simp [setLocBytes, hj])',
        '',
        'private theorem ls_emit_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {msgId : Nat} {cFields : List CExtFieldExpr} {cVals : List CExtVal}',
        '    {irName : Nat} {irFields : List TypedMachine.FieldExpr}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hc : evalExtFields cfg cm.byteCap c env FSA_OK cFields = some (cVals, FSA_OK))',
        '    (hm : emitMatchesIR { msgId := msgId, fields := cVals } { name := irName, fields := irFields.map (fun fe => { slot := fe.slot, kind := fe.kind, value := TypedMachine.eval s fields fe.expression }) })',
        '    (hem : emitsMatchIR em iem)',
        '    (hcont : ∀ em\' iem\', emitsMatchIR em\' iem\' →',
        '        ∃ cf emf sf iemf,',
        '          evalExtStmts cfg cm c env em\' FSA_OK restC = some (cf, emf, FSA_OK) ∧',
        '          TypedMachine.work restIR s fields iem\' = .ok (sf, iemf) ∧',
        '          P cf emf sf iemf) :',
        '    ∃ cf emf sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.pushEmit msgId cFields :: restC) = some (cf, emf, FSA_OK) ∧',
        '      TypedMachine.work (.emit irName irFields :: restIR) s fields iem = .ok (sf, iemf) ∧',
        '      P cf emf sf iemf := by',
        '  unfold evalExtStmts; simp only [ne_eq, not_true_eq_false, ↓reduceIte]',
        '  rw [hc]; dsimp only [Option.bind, Bind.bind]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]',
        '  dsimp only [TypedMachine.work]',
        '  exact hcont _ _ (emitsMatchIR_append_single hem hm)',
        '',
        'private theorem ls_done {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hp : P c em s iem) :',
        '    ∃ cf emf sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK [] = some (cf, emf, FSA_OK) ∧',
        '      TypedMachine.work [] s fields iem = .ok (sf, iemf) ∧',
        '      P cf emf sf iemf :=',
        '  ⟨c, em, s, iem, rfl, rfl, hp⟩',
        '',
        'private theorem list_drop_take_drop {α : Type} (xs : List α) (s len : Nat) :',
        '    xs.drop s = (xs.drop s).take len ++ xs.drop (s + len) := by',
        '  rw [← List.drop_drop, List.take_append_drop]',
        '',
        'private theorem ls_bc_assign_svar_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {slot : Nat} {irKind : TypedIR.Kind} {irSlot : Nat}',
        '    {cRhs : CExtIExpr} {irRhs : TypedIR.Expr irKind}',
        '    {v : Int} {irV : TypedIR.Value irKind}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hc : evalExtI cfg cm.byteCap c env FSA_OK cRhs = some (v, FSA_OK))',
        '    (hir : TypedMachine.eval s fields irRhs = irV)',
        '    (hrel\' : ExtTimedStateRelM (setExtSVar c slot v) { s with values := setValue irKind irSlot irV s.values })',
        '    (hcont : ∀ c\' s\', ExtTimedStateRelM c\' s\' → s\'.now = s.now →',
        '        c\'.state = c.state → c\'.nowMs = c.nowMs →',
        '        c\'.svars slot = v →',
        '        (∀ j, j ≠ slot → c\'.svars j = c.svars j) →',
        '        (∀ j, c\'.bvars j = c.bvars j) →',
        '        (∀ j, c\'.active j = c.active j) →',
        '        (∀ j, c\'.due j = c.due j) →',
        '        ∃ cf emf e sf iemf,',
        '          evalExtStmts cfg cm c\' env em FSA_OK restC = some (cf, emf, e) ∧',
        '          ((e = FSA_OK ∧ TypedMachine.work restIR s\' fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP)) :',
        '    ∃ cf emf e sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.assignSVar slot cRhs :: restC) = some (cf, emf, e) ∧',
        '      ((e = FSA_OK ∧ TypedMachine.work (.assign irKind irSlot irRhs :: restIR) s fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP) := by',
        '  unfold evalExtStmts; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '  dsimp only [TypedMachine.work]; rw [hir]',
        '  exact hcont (setExtSVar c slot v) { s with values := setValue irKind irSlot irV s.values }',
        '    hrel\' rfl rfl rfl (by simp [setExtSVar]) (fun j hj => by simp [setExtSVar, hj])',
        '    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)',
        '',
        'private theorem ls_bc_assign_bvar_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {slot : Nat} {irSlot : Nat}',
        '    {cRhs : CExtBExpr} {irRhs : TypedIR.Expr .octets}',
        '    {bs : Bytes}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hc : evalExtB cfg cm.byteCap c env FSA_OK cRhs = some (bs, FSA_OK))',
        '    (hcap : bs.length ≤ cm.bvarCaps.getD slot 0)',
        '    (hir : TypedMachine.eval s fields irRhs = bs)',
        '    (hrel\' : ExtTimedStateRelM (setExtBVar c slot bs) { s with values := setValue .octets irSlot bs s.values })',
        '    (hcont : ∀ c\' s\', ExtTimedStateRelM c\' s\' → s\'.now = s.now →',
        '        c\'.state = c.state → c\'.nowMs = c.nowMs →',
        '        (∀ j, c\'.svars j = c.svars j) →',
        '        (∀ j, j ≠ slot → c\'.bvars j = c.bvars j) →',
        '        c\'.bvars slot = bs →',
        '        (∀ j, c\'.active j = c.active j) →',
        '        (∀ j, c\'.due j = c.due j) →',
        '        ∃ cf emf e sf iemf,',
        '          evalExtStmts cfg cm c\' env em FSA_OK restC = some (cf, emf, e) ∧',
        '          ((e = FSA_OK ∧ TypedMachine.work restIR s\' fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP)) :',
        '    ∃ cf emf e sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.assignBVar slot cRhs :: restC) = some (cf, emf, e) ∧',
        '      ((e = FSA_OK ∧ TypedMachine.work (.assign .octets irSlot irRhs :: restIR) s fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP) := by',
        '  unfold evalExtStmts; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '  rw [fsaAssignBvar_ok _ _ _ hcap]',
        '  dsimp only [TypedMachine.work]; rw [hir]',
        '  exact hcont (setExtBVar c slot bs) { s with values := setValue .octets irSlot bs s.values }',
        '    hrel\' rfl rfl rfl (fun _ => rfl) (fun j hj => by simp [setExtBVar, hj])',
        '    (by simp [setExtBVar]) (fun _ => rfl) (fun _ => rfl)',
        '',
        'private theorem ls_bc_if_append_bvar_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {cond : CExtIExpr} {slot maxLen : Nat} {irSlot : Nat}',
        '    {cRhs : CExtBExpr} {irRhs : TypedIR.Expr .octets}',
        '    {p : Bool} {bs : Bytes}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hcond : evalExtI cfg cm.byteCap c env FSA_OK cond = some (if p then 1 else 0, FSA_OK))',
        '    (hrhs : p = true → evalExtB cfg cm.byteCap c env FSA_OK cRhs = some (bs, FSA_OK))',
        '    (hcap_new : p = true → ((c.bvars slot ++ bs).take maxLen).length ≤ cm.bvarCaps.getD slot 0)',
        '    (hcap_old : (c.bvars slot).length ≤ cm.bvarCaps.getD slot 0)',
        '    (hir : TypedMachine.eval s fields irRhs = (if p then (c.bvars slot ++ bs).take maxLen else c.bvars slot))',
        '    (hrel\' : ExtTimedStateRelM (setExtBVar c slot (if p then (c.bvars slot ++ bs).take maxLen else c.bvars slot)) { s with values := setValue .octets irSlot (if p then (c.bvars slot ++ bs).take maxLen else c.bvars slot) s.values })',
        '    (hov_tail : p = true → (c.bvars slot).length + bs.length > cm.byteCap →',
        '        ∃ cf emf e, evalExtStmts cfg cm c env em FSA_ERR_BYTE_CAP restC = some (cf, emf, e) ∧ e = FSA_ERR_BYTE_CAP)',
        '    (hcont : ∀ c\' s\', ExtTimedStateRelM c\' s\' → s\'.now = s.now →',
        '        c\'.state = c.state → c\'.nowMs = c.nowMs →',
        '        (∀ j, c\'.svars j = c.svars j) →',
        '        (∀ j, j ≠ slot → c\'.bvars j = c.bvars j) →',
        '        (c\'.bvars slot).length ≤ cm.bvarCaps.getD slot 0 →',
        '        (∀ j, c\'.active j = c.active j) →',
        '        (∀ j, c\'.due j = c.due j) →',
        '        ∃ cf emf e sf iemf,',
        '          evalExtStmts cfg cm c\' env em FSA_OK restC = some (cf, emf, e) ∧',
        '          ((e = FSA_OK ∧ TypedMachine.work restIR s\' fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP)) :',
        '    ∃ cf emf e sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.ifAppendBVar cond slot cRhs maxLen :: restC) = some (cf, emf, e) ∧',
        '      ((e = FSA_OK ∧ TypedMachine.work (.assign .octets irSlot irRhs :: restIR) s fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP) := by',
        '  unfold evalExtStmts; rw [hcond]; dsimp only [Option.bind, Bind.bind]',
        '  cases p',
        '  · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at hir hrel\' ⊢',
        '    have hst : setExtBVar c slot (c.bvars slot) = c := setExtBVar_self c slot',
        '    rw [hst] at hrel\'',
        '    dsimp only [TypedMachine.work]; rw [hir]',
        '    exact hcont c { s with values := setValue .octets irSlot (c.bvars slot) s.values }',
        '      hrel\' rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) hcap_old (fun _ => rfl) (fun _ => rfl)',
        '  · simp only [↓reduceIte, show ((1 : Int) != 0) = true by decide] at hir hrel\' ⊢',
        '    rw [hrhs rfl]; dsimp only [Option.bind, Bind.bind]',
        '    by_cases hsum : (c.bvars slot).length + bs.length ≤ cm.byteCap',
        '    · have h1 : (c.bvars slot).length ≤ cm.byteCap := by omega',
        '      have hlen_t : min ((c.bvars slot).length + bs.length) maxLen ≤ cm.bvarCaps.getD slot 0 := by',
        '        have hc_n := hcap_new rfl; simp only [List.length_take, List.length_append] at hc_n; omega',
        '      rw [fsaAppendBvar_ok cm.byteCap (cm.bvarCaps.getD slot 0) maxLen (c.bvars slot) bs h1 hsum hlen_t]',
        '      dsimp only [TypedMachine.work]; rw [hir]',
        '      exact hcont (setExtBVar c slot ((c.bvars slot ++ bs).take maxLen))',
        '        { s with values := setValue .octets irSlot ((c.bvars slot ++ bs).take maxLen) s.values }',
        '        hrel\' rfl rfl rfl (fun _ => rfl) (fun j hj => by simp [setExtBVar, hj])',
        '        (by simpa [setExtBVar] using hcap_new rfl) (fun _ => rfl) (fun _ => rfl)',
        '    · have hgt : (c.bvars slot).length + bs.length > cm.byteCap := by omega',
        '      have hbc : fsaAppendBvar cm.byteCap (cm.bvarCaps.getD slot 0) maxLen (c.bvars slot) bs FSA_OK = (c.bvars slot, FSA_ERR_BYTE_CAP) := by',
        '        unfold fsaAppendBvar FSA_OK',
        '        have hno : ¬ ((c.bvars slot).length > cm.byteCap ∨ bs.length > cm.byteCap - (c.bvars slot).length) → False := fun h => by omega',
        '        by_cases hc1 : (c.bvars slot).length > cm.byteCap ∨ bs.length > cm.byteCap - (c.bvars slot).length',
        '        · simp [hc1]',
        '        · exact False.elim (hno hc1)',
        '      rw [hbc, setExtBVar_self]',
        '      rcases hov_tail rfl hgt with ⟨cf, emf, e, hst, he⟩',
        '      exact ⟨cf, emf, e, s, iem, hst, Or.inr he⟩',
        '',
        'private theorem ls_bc_let_int_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {id : Nat} {cRhs : CExtIExpr} {v : Int}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hc : evalExtI cfg cm.byteCap c env FSA_OK cRhs = some (v, FSA_OK))',
        '    (hcont : ∀ env\', env\'.locInt id = v → env\'.evInt = env.evInt → env\'.evBytes = env.evBytes → (∀ j, j ≠ id → env\'.locInt j = env.locInt j) → env\'.locBytes = env.locBytes →',
        '        ∃ cf emf e sf iemf,',
        '          evalExtStmts cfg cm c env\' em FSA_OK restC = some (cf, emf, e) ∧',
        '          ((e = FSA_OK ∧ TypedMachine.work restIR s fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP)) :',
        '    ∃ cf emf e sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.letInt id cRhs :: restC) = some (cf, emf, e) ∧',
        '      ((e = FSA_OK ∧ TypedMachine.work restIR s fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP) := by',
        '  unfold evalExtStmts; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '  exact hcont (setLocInt env id v) (by simp [setLocInt]) rfl rfl (fun j hj => by simp [setLocInt, hj]) rfl',
        '',
        'private theorem ls_bc_let_bytes_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {id : Nat} {cRhs : CExtBExpr} {bs : Bytes}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hc : evalExtB cfg cm.byteCap c env FSA_OK cRhs = some (bs, FSA_OK))',
        '    (hcont : ∀ env\', env\'.locBytes id = bs → env\'.evInt = env.evInt → env\'.evBytes = env.evBytes → env\'.locInt = env.locInt → (∀ j, j ≠ id → env\'.locBytes j = env.locBytes j) →',
        '        ∃ cf emf e sf iemf,',
        '          evalExtStmts cfg cm c env\' em FSA_OK restC = some (cf, emf, e) ∧',
        '          ((e = FSA_OK ∧ TypedMachine.work restIR s fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP)) :',
        '    ∃ cf emf e sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.letBytes id cRhs :: restC) = some (cf, emf, e) ∧',
        '      ((e = FSA_OK ∧ TypedMachine.work restIR s fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP) := by',
        '  unfold evalExtStmts; rw [hc]; dsimp only [Option.bind, Bind.bind]',
        '  exact hcont (setLocBytes env id bs) (by simp [setLocBytes]) rfl rfl rfl (fun j hj => by simp [setLocBytes, hj])',
        '',
        'private theorem ls_bc_emit_step {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {msgId : Nat} {cFields : List CExtFieldExpr} {cVals : List CExtVal}',
        '    {irName : Nat} {irFields : List TypedMachine.FieldExpr}',
        '    {restC : List CExtStmt} {restIR : List TypedMachine.Action}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hc : evalExtFields cfg cm.byteCap c env FSA_OK cFields = some (cVals, FSA_OK))',
        '    (hm : emitMatchesIR { msgId := msgId, fields := cVals } { name := irName, fields := irFields.map (fun fe => { slot := fe.slot, kind := fe.kind, value := TypedMachine.eval s fields fe.expression }) })',
        '    (hem : emitsMatchIR em iem)',
        '    (hcont : ∀ em\' iem\', emitsMatchIR em\' iem\' →',
        '        ∃ cf emf e sf iemf,',
        '          evalExtStmts cfg cm c env em\' FSA_OK restC = some (cf, emf, e) ∧',
        '          ((e = FSA_OK ∧ TypedMachine.work restIR s fields iem\' = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP)) :',
        '    ∃ cf emf e sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK (.pushEmit msgId cFields :: restC) = some (cf, emf, e) ∧',
        '      ((e = FSA_OK ∧ TypedMachine.work (.emit irName irFields :: restIR) s fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP) := by',
        '  unfold evalExtStmts; simp only [ne_eq, not_true_eq_false, ↓reduceIte]',
        '  rw [hc]; dsimp only [Option.bind, Bind.bind]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]',
        '  dsimp only [TypedMachine.work]',
        '  exact hcont _ _ (emitsMatchIR_append_single hem hm)',
        '',
        'private theorem ls_bc_done {cfg : CExtRuntimeCfg} {cm : CExtModule}',
        '    {c : CExtMachine} {s : Snapshot} {env : CExtEnv} {fields : TypedIR.Values}',
        '    {em : List CEmit} {iem : List TypedMachine.Message}',
        '    {P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop}',
        '    (hp : P c em s iem) :',
        '    ∃ cf emf e sf iemf,',
        '      evalExtStmts cfg cm c env em FSA_OK [] = some (cf, emf, e) ∧',
        '      ((e = FSA_OK ∧ TypedMachine.work [] s fields iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP) :=',
        '  ⟨c, em, FSA_OK, s, iem, rfl, Or.inl ⟨rfl, rfl, hp⟩⟩',
        '',
    ]

    # Per-slot O(1) relation update lemmas for lockstep action proofs
    def _unpack_tuple_names(prefix: str, count: int) -> str:
        if count == 0:
            return ''
        return ', '.join(f'{prefix}_{i}' for i in range(count))

    for ci, gi in enumerate(svar_ir_slots):
        vt = var_types[gi]
        if vt == 'int':
            sig_v, ty_v, hyp_v, new_e = '(v : Int)', '.integer', '(hi64 : inI64 v)', '⟨trivial, hi64⟩'
            val_e = 'v'
        elif vt == 'bool':
            sig_v, ty_v, hyp_v, new_e = '(v : Int) (b : Bool)', '.boolean', '(hvb : v = if b then 1 else 0)', '⟨hvb, by cases b <;> simp [hvb]⟩'
            val_e = 'b'
        elif vt == 'seq32':
            sig_v, ty_v, hyp_v, new_e = '(v : Int) (sv : ValueOps.Seq32)', '.sequence', '(hvs : v = Int.ofNat sv.val)', '⟨hvs, by rw [hvs]; exact Int.natCast_nonneg _, by have := sv.isLt; rw [hvs, Int.ofNat_eq_natCast]; omega⟩'
            val_e = 'sv'
        else:
            continue
        lines.append(f'private theorem rel_set_svar_{ci} (c : CExtMachine) (s : Snapshot) {sig_v}')
        lines.append(f'    (hrel : ExtTimedStateRelM c s) {hyp_v} :')
        lines.append(f'    ExtTimedStateRelM (setExtSVar c {ci} v) {{ s with values := setValue {ty_v} {gi} {val_e} s.values }} := by')
        lines.append(f'  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, ?_, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2⟩')
        if num_svars == 1:
            lines.append(f'  simp only [setExtSVar, setValue, ↓reduceIte]; exact {new_e}')
        else:
            lines.append(f'  rcases hrel.2.2.2.1 with ⟨{_unpack_tuple_names("_h", num_svars)}⟩')
            parts_t = []
            for j in range(num_svars):
                if j == ci:
                    parts_t.append(f'(by simp only [setExtSVar, setValue, ↓reduceIte]; exact {new_e})')
                else:
                    parts_t.append(f'(by simp only [setExtSVar, setValue, Nat.reduceEqDiff, ↓reduceIte]; exact _h_{j})')
            lines.append('  exact ⟨' + ', '.join(parts_t) + '⟩')
        lines.append('')

    for ci, gi in enumerate(bvar_ir_slots):
        lines.append(f'private theorem rel_set_bvar_{ci} (c : CExtMachine) (s : Snapshot) (bs : Bytes)')
        lines.append(f'    (hrel : ExtTimedStateRelM c s) (hlen : bs.length ≤ {bvar_caps[ci]}) :')
        lines.append(f'    ExtTimedStateRelM (setExtBVar c {ci} bs) {{ s with values := setValue .octets {gi} bs s.values }} := by')
        lines.append(f'  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, ?_, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2⟩')
        if num_bvars == 1:
            lines.append(f'  simp only [setExtBVar, setValue, ↓reduceIte]; exact ⟨trivial, hlen⟩')
        else:
            lines.append(f'  rcases hrel.2.2.2.2.1 with ⟨{_unpack_tuple_names("_h", num_bvars)}⟩')
            parts_t = []
            for j in range(num_bvars):
                if j == ci:
                    parts_t.append(f'(by simp only [setExtBVar, setValue, ↓reduceIte]; exact ⟨trivial, hlen⟩)')
                else:
                    parts_t.append(f'(by simp only [setExtBVar, setValue, Nat.reduceEqDiff, ↓reduceIte]; exact _h_{j})')
            lines.append('  exact ⟨' + ', '.join(parts_t) + '⟩')
        lines.append('')

    # Build `argsMatchesIR` per event schema
    ev_cases: list[str] = []
    for ei, krow in enumerate(ev_kinds):
        binds = []
        checks = []
        for fi, k in enumerate(krow):
            if k == 0:
                binds.append(f'CExtVal.int v{fi}')
                checks.append(f'(fields.integers {fi} = v{fi} ∧ inI64 v{fi})')
            elif k == 1:
                binds.append(f'CExtVal.int v{fi}')
                checks.append(f'(v{fi} = (if fields.booleans {fi} then 1 else 0) ∧ (v{fi} = 0 ∨ v{fi} = 1))')
            elif k == 2:
                binds.append(f'CExtVal.int v{fi}')
                checks.append(f'(v{fi} = Int.ofNat (fields.sequences {fi}).val ∧ 0 ≤ v{fi} ∧ v{fi} < 4294967296)')
            elif k == 3:
                binds.append(f'CExtVal.bytes b{fi}')
                checks.append(f'(fields.buffers {fi} = b{fi} ∧ b{fi}.length ≤ {byte_cap})')
            else:
                raise ValueError(f'Unsupported event field kind {k} in event {ei} field {fi}')
        rhs = ' ∧ '.join(checks) if checks else 'True'
        ev_cases.append(f'  | {ei}, [{", ".join(binds)}] => {rhs}')
    ev_cases.append('  | _, _ => False')
    lines.extend([
        'def argsMatchesIR (ev : Nat) (args : List CExtVal) (fields : TypedIR.Values) : Prop :=',
        '  match ev, args with',
        *ev_cases,
        '',
    ])

    # Event norm helper theorem
    lines.extend([
        f'private theorem fsaNorm_ok_{modes[0].replace("-", "_")} (ev : Nat) (args : List CExtVal) (fields : TypedIR.Values)',
        f'    (hev : ev < {num_events}) (horig : ({_llist_nat(ev_origin)}).getD ev 1 = 0)',
        f'    (hargs : argsMatchesIR ev args fields) :',
        f'    fsaNormExtEventArgs cModule_{"fast" if modes[0] == "system-fast" else "strict"} ev args = FSA_OK := by',
    ])
    lines.pop(); lines.pop(); lines.pop(); lines.pop()

    # Emit shared timer minimum helper lemmas ONCE per file (independent of mode)
    lines.extend([
        'private theorem nextTimer_fold_min_due (ls : List TimerEntry) (acc : TimerEntry) (te : TimerEntry)',
        '    (hfl : ls.foldl (fun best entry => match best with | none => some entry | some b => if entry.due < b.due ∨ entry.due = b.due ∧ entry.timer < b.timer then some entry else best) (some acc) = some te) :',
        '    (te.due < acc.due ∨ (te.due = acc.due ∧ te.timer ≤ acc.timer)) ∧',
        '    ∀ x ∈ ls, te.due < x.due ∨ (te.due = x.due ∧ te.timer ≤ x.timer) := by',
        '  induction ls generalizing acc with',
        '  | nil =>',
        '    simp at hfl; subst hfl; exact ⟨Or.inr ⟨rfl, Nat.le_refl _⟩, fun x hx => by simp at hx⟩',
        '  | cons hd tl ih =>',
        '    dsimp only [List.foldl_cons] at hfl',
        '    by_cases hwin : hd.due < acc.due ∨ (hd.due = acc.due ∧ hd.timer < acc.timer)',
        '    · simp only [hwin, ↓reduceIte] at hfl',
        '      rcases ih hd hfl with ⟨h_hd, h_tl⟩',
        '      refine ⟨by omega, fun x hx => ?_⟩',
        '      rcases List.mem_cons.mp hx with rfl | hx\'',
        '      · exact h_hd',
        '      · exact h_tl x hx\'',
        '    · simp only [hwin, ↓reduceIte] at hfl',
        '      rcases ih acc hfl with ⟨h_acc, h_tl⟩',
        '      refine ⟨h_acc, fun x hx => ?_⟩',
        '      rcases List.mem_cons.mp hx with rfl | hx\'',
        '      · omega',
        '      · exact h_tl x hx\'',
        '',
        'private theorem nextTimer_optimal (s : Snapshot) (te : TimerEntry)',
        '    (hn : nextTimer s = some te) :',
        '    te ∈ s.timers ∧ ∀ x ∈ s.timers, te.due < x.due ∨ (te.due = x.due ∧ te.timer ≤ x.timer) := by',
        '  refine ⟨(TimerMinimum.next_info s te hn).1, ?_⟩',
        '  cases ht : s.timers with',
        '  | nil => have hm := (TimerMinimum.next_info s te hn).1; simp [ht] at hm',
        '  | cons hd tl =>',
        '    unfold nextTimer at hn; rw [ht] at hn; dsimp only [List.foldl_cons] at hn',
        '    rcases nextTimer_fold_min_due tl hd te hn with ⟨h_hd, h_tl⟩',
        '    intro x hx; rcases List.mem_cons.mp hx with rfl | hx\'',
        '    · exact h_hd',
        '    · exact h_tl x hx\'',
        '',
        'private theorem nextTimer_none_imp_nil (s : Snapshot) (hn : nextTimer s = none) : s.timers = [] := by',
        '  cases ht : s.timers with',
        '  | nil => rfl',
        '  | cons hd tl =>',
        '    exfalso',
        '    have hfold : ∀ (ls : List TimerEntry) (acc : TimerEntry),',
        '        ls.foldl (fun best entry => match best with | none => some entry | some b => if entry.due < b.due ∨ entry.due = b.due ∧ entry.timer < b.timer then some entry else best) (some acc) ≠ none := by',
        '      intro ls; induction ls with',
        '      | nil => intro acc; simp',
        '      | cons x xs ih => intro acc; dsimp only [List.foldl_cons]; split <;> exact ih _',
        '    have hns := hn; unfold nextTimer at hns; rw [ht] at hns; dsimp only [List.foldl_cons] at hns',
        '    exact hfold tl hd hns',
        '',
    ])

    # Build generic `hinv_to_facts` from `model['invariants']` (supports `and`, `le`, `ge`, `bytes_len`, `var`, `int`).
    var_to_ir_slot = {vn: gi for gi, vn in enumerate(var_names)}
    bvar_ir_set = set(bvar_ir_slots)
    def _parse_inv_expr_prop_and_pf(node: Any, hname: str, step_lines: list[str]) -> tuple[str, str, list[str]] | None:
        if isinstance(node, dict) and node.get('op') == 'and' and len(node.get('args', [])) == 2:
            step_lines.append(f'  rcases eval_boolAnd_eq_true_r {hname} with ⟨{hname}_l, {hname}_r⟩')
            lp = _parse_inv_expr_prop_and_pf(node['args'][0], f'{hname}_l', step_lines)
            rp = _parse_inv_expr_prop_and_pf(node['args'][1], f'{hname}_r', step_lines)
            if lp is None or rp is None:
                return None
            return f'({lp[0]} ∧ {rp[0]})', f'⟨{lp[1]}, {rp[1]}⟩', lp[2] + rp[2]
        if isinstance(node, dict) and node.get('op') in ('le', 'ge') and len(node.get('args', [])) == 2:
            op = node['op']
            def _scalar(x: Any) -> tuple[str, bool] | None:
                if isinstance(x, int) and not isinstance(x, bool):
                    return (_lint(x), False)
                if isinstance(x, dict) and 'var' in x and x['var'] in var_to_ir_slot:
                    gi = var_to_ir_slot[x['var']]
                    if gi not in bvar_ir_set:
                        return (f's.values.integers {gi}', False)
                if isinstance(x, dict) and x.get('op') == 'bytes_len' and len(x.get('args', [])) == 1:
                    inner = x['args'][0]
                    if isinstance(inner, dict) and 'var' in inner and inner['var'] in var_to_ir_slot:
                        gi = var_to_ir_slot[inner['var']]
                        if gi in bvar_ir_set:
                            return (f'(s.values.buffers {gi}).length', True)
                return None
            lhs = _scalar(node['args'][0])
            rhs = _scalar(node['args'][1])
            if lhs is None or rhs is None:
                return None
            lem = 'eval_intLe_eq_true_r' if op == 'le' else 'eval_intGe_eq_true_r'
            if lhs[1] and not rhs[1]:
                if op == 'le':
                    prop = f'{lhs[0]} ≤ ({rhs[0]}).toNat'
                    # Prefer clean Nat literal when rhs is nonneg int literal
                    if isinstance(node['args'][1], int) and node['args'][1] >= 0:
                        prop = f'{lhs[0]} ≤ {node["args"][1]}'
                    pf = f'(by have _ht := {lem} {hname}; simp only [TypedIR.eval, TypedIR.getValue, Value] at _ht; exact Int.ofNat_le.mp _ht)'
                    return prop, pf, [f'show {lhs[0]} ≤ {node["args"][1]} from ...' if isinstance(node['args'][1], int) and node['args'][1] >= 0 else '']
            if not lhs[1] and not rhs[1]:
                prop = f'({lhs[0]} ≤ {rhs[0]})' if op == 'le' else f'({rhs[0]} ≤ {lhs[0]})'
                pf = f'(by have _ht := {lem} {hname}; simp only [TypedIR.eval, TypedIR.getValue, Value] at _ht; exact _ht)'
                return prop, pf, ['']
        return None

    inv_list = list(model.get('invariants', []))
    hinv_fact_props: list[str] = []
    hinv_fact_pfs: list[str] = []
    hinv_fact_steps: list[str] = []
    hinv_fact_bvar_names: list[tuple[str, int]] = []
    hinv_fact_int_names: list[str] = []
    def _parse_inv_expr_prop_and_pf_v2(node: Any, hname: str, step_lines: list[str]) -> tuple[str, str, str] | None:
        if isinstance(node, dict) and node.get('op') == 'and' and len(node.get('args', [])) == 2:
            step_lines.append(f'  rcases eval_boolAnd_eq_true_r {hname} with ⟨{hname}_l, {hname}_r⟩')
            lp = _parse_inv_expr_prop_and_pf_v2(node['args'][0], f'{hname}_l', step_lines)
            rp = _parse_inv_expr_prop_and_pf_v2(node['args'][1], f'{hname}_r', step_lines)
            if lp is None or rp is None:
                return None
            return f'({lp[0]} ∧ {rp[0]})', f'⟨{lp[1]}, {rp[1]}⟩', f'(by apply (Bool.and_eq_true _ _).mpr; exact ⟨{lp[2]}, {rp[2]}⟩)'
        if isinstance(node, dict) and node.get('op') in ('le', 'ge') and len(node.get('args', [])) == 2:
            op = node['op']
            def _scalar(x: Any) -> tuple[str, bool] | None:
                if isinstance(x, int) and not isinstance(x, bool):
                    return (_lint(x), False)
                if isinstance(x, dict) and 'var' in x and x['var'] in var_to_ir_slot:
                    gi = var_to_ir_slot[x['var']]
                    if gi not in bvar_ir_set:
                        return (f's.values.integers {gi}', False)
                if isinstance(x, dict) and x.get('op') == 'bytes_len' and len(x.get('args', [])) == 1:
                    inner = x['args'][0]
                    if isinstance(inner, dict) and 'var' in inner and inner['var'] in var_to_ir_slot:
                        gi = var_to_ir_slot[inner['var']]
                        if gi in bvar_ir_set:
                            return (f'(s.values.buffers {gi}).length', True)
                return None
            lhs = _scalar(node['args'][0])
            rhs = _scalar(node['args'][1])
            if lhs is None or rhs is None:
                return None
            lem = 'eval_intLe_eq_true_r' if op == 'le' else 'eval_intGe_eq_true_r'
            if lhs[1] and not rhs[1] and op == 'le' and isinstance(node['args'][1], int) and node['args'][1] >= 0:
                prop = f'{lhs[0]} ≤ {node["args"][1]}'
                pf = f'(by have _ht := {lem} {hname}; simp only [TypedIR.eval, TypedIR.getValue, Value] at _ht; exact Int.ofNat_le.mp _ht)'
                conv = f'(by apply decide_eq_true_iff.mpr; dsimp only [TypedIR.eval, TypedIR.getValue, Value]; exact Int.ofNat_le.mpr (by omega))'
                return prop, pf, conv
            if lhs[1] and not rhs[1] and op == 'ge' and isinstance(node['args'][1], int) and node['args'][1] >= 0:
                prop = f'{node["args"][1]} ≤ {lhs[0]}'
                pf = f'(by have _ht := {lem} {hname}; simp only [TypedIR.eval, TypedIR.getValue, Value] at _ht; exact Int.ofNat_le.mp _ht)'
                conv = f'(by apply decide_eq_true_iff.mpr; dsimp only [TypedIR.eval, TypedIR.getValue, Value]; exact Int.ofNat_le.mpr (by omega))'
                return prop, pf, conv
            if not lhs[1] and rhs[1] and op == 'le' and isinstance(node['args'][0], int) and node['args'][0] >= 0:
                prop = f'{node["args"][0]} ≤ {rhs[0]}'
                pf = f'(by have _ht := {lem} {hname}; simp only [TypedIR.eval, TypedIR.getValue, Value] at _ht; exact Int.ofNat_le.mp _ht)'
                conv = f'(by apply decide_eq_true_iff.mpr; dsimp only [TypedIR.eval, TypedIR.getValue, Value]; exact Int.ofNat_le.mpr (by omega))'
                return prop, pf, conv
            if not lhs[1] and rhs[1] and op == 'ge' and isinstance(node['args'][0], int) and node['args'][0] >= 0:
                prop = f'{rhs[0]} ≤ {node["args"][0]}'
                pf = f'(by have _ht := {lem} {hname}; simp only [TypedIR.eval, TypedIR.getValue, Value] at _ht; exact Int.ofNat_le.mp _ht)'
                conv = f'(by apply decide_eq_true_iff.mpr; dsimp only [TypedIR.eval, TypedIR.getValue, Value]; exact Int.ofNat_le.mpr (by omega))'
                return prop, pf, conv
            if lhs[1] and rhs[1]:
                prop = f'{lhs[0]} ≤ {rhs[0]}' if op == 'le' else f'{rhs[0]} ≤ {lhs[0]}'
                pf = f'(by have _ht := {lem} {hname}; simp only [TypedIR.eval, TypedIR.getValue, Value] at _ht; exact Int.ofNat_le.mp _ht)'
                conv = f'(by apply decide_eq_true_iff.mpr; dsimp only [TypedIR.eval, TypedIR.getValue, Value]; exact Int.ofNat_le.mpr (by omega))'
                return prop, pf, conv
            if not lhs[1] and not rhs[1]:
                prop = f'({lhs[0]} ≤ {rhs[0]})' if op == 'le' else f'({rhs[0]} ≤ {lhs[0]})'
                pf = f'(by have _ht := {lem} {hname}; simp only [TypedIR.eval, TypedIR.getValue, Value] at _ht; exact _ht)'
                conv = f'(by apply decide_eq_true_iff.mpr; dsimp only [TypedIR.eval, TypedIR.getValue, Value]; omega)'
                return prop, pf, conv
        return None

    inv_list = list(model.get('invariants', []))
    hinv_fact_convs: list[str] = []
    hinv_extract_ok = len(inv_list) > 0
    for idx_i, inv_obj in enumerate(inv_list):
        parsed_i = _parse_inv_expr_prop_and_pf_v2(inv_obj.get('assert'), f'_hi{idx_i}', hinv_fact_steps)
        if parsed_i is None:
            hinv_extract_ok = False
            break
        hinv_fact_props.append(parsed_i[0])
        hinv_fact_pfs.append(parsed_i[1])
        hinv_fact_convs.append(parsed_i[2])

    if hinv_extract_ok:
        def _lean_and(xs: list[str]) -> str:
            return xs[0] if len(xs) == 1 else f'{xs[0]} ∧ {_lean_and(xs[1:])}'
        def _lean_tuple(xs: list[str]) -> str:
            return xs[0] if len(xs) == 1 else f'⟨{xs[0]}, {_lean_tuple(xs[1:])}⟩'
        hnames_csv = ', '.join(f'_hi{idx_i}' for idx_i in range(len(inv_list)))
        def _flatten_fact_names(node: Any, prefix: str) -> list[str]:
            if isinstance(node, dict) and node.get('op') == 'and' and len(node.get('args', [])) == 2:
                return _flatten_fact_names(node['args'][0], f'{prefix}_l') + _flatten_fact_names(node['args'][1], f'{prefix}_r')
            return [prefix]
        def _pat_of_node(node: Any, prefix: str) -> str:
            if isinstance(node, dict) and node.get('op') == 'and' and len(node.get('args', [])) == 2:
                return f'⟨{_pat_of_node(node["args"][0], f"{prefix}_l")}, {_pat_of_node(node["args"][1], f"{prefix}_r")}⟩'
            return prefix
        rc_pats = [_pat_of_node(inv_obj.get('assert'), f'_hf{idx_i}') for idx_i, inv_obj in enumerate(inv_list)]
        rc_pat_str = rc_pats[0] if len(rc_pats) == 1 else f'⟨{", ".join(rc_pats)}⟩'
        hinv_rcases_pat = rc_pat_str
        all_flat_names = []
        for idx_i, inv_obj in enumerate(inv_list):
            all_flat_names.extend(_flatten_fact_names(inv_obj.get('assert'), f'_hf{idx_i}'))
        lines.extend([
            'private theorem hinv_to_facts (s : Snapshot) (hinv : invariantsHold Approved.model s = true) :',
            f'    {_lean_and(hinv_fact_props)} := by',
            f'  simp only [invariantsHold, Approved.model, {inv_ir_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context] at hinv',
            f'  rcases hinv with ⟨{hnames_csv}⟩' if len(inv_list) > 1 else f'  have _hi0 := hinv',
            *hinv_fact_steps,
            f'  exact {_lean_tuple(hinv_fact_pfs)}',
            '',
            'private theorem facts_to_hinv (s : Snapshot)',
            f'    (hf : {_lean_and(hinv_fact_props)}) :',
            '    invariantsHold Approved.model s = true := by',
            f'  rcases hf with {rc_pat_str}',
            f'  simp only [invariantsHold, Approved.model, {inv_ir_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context]',
            f'  exact {_lean_tuple(hinv_fact_convs)}'.replace('_hi', '_hf'),
            '',
        ])

    # Emit structural timer property theorems per mode
    for mode in modes:
        tag = 'fast' if mode == 'system-fast' else 'strict'
        t_cbe = f'commit_before_emit_{tag}'
        t_due = f'due_gt_strict_{tag}'
        t_tie = f'tie_break_lt_{tag}'
        t_exp = f'expiring_cancels_{tag}'
        t_tsort = f'timer_names_sorted_{tag}'
        t_tev = f'timer_events_match_ir_{tag}'
        t_init = f'init_refines_{tag}'

        # Build `cInitMachine_{tag}` from actual parsed `init()` assignments & bvar_inits
        init_info = parsed_by_mode[mode]['parsed_bodies']['init']
        init_state = 0
        init_svars_map: dict[int, int] = {}
        init_bvars_map: dict[int, list[int]] = {}
        for asn in init_info.get('assignments', []):
            tgt = asn.get('target') or asn
            val_n = asn.get('value') or {}
            if val_n.get('kind') == 'int':
                if asn.get('kind') == 'set_state' or tgt.get('field') == 'state':
                    init_state = int(val_n['value'])
                elif asn.get('kind') == 'set_svar' and isinstance(asn.get('slot'), int):
                    init_svars_map[int(asn['slot'])] = int(val_n['value'])
        for bi in init_info.get('bvar_inits', []):
            slot = int(bi['slot'])
            if bi['kind'] == 'zero_bvar':
                init_bvars_map[slot] = [0] * int(bi['len'])
            elif bi['kind'] == 'assign_bvar':
                bv = bi['value']
                if bv.get('kind') == 'byte_array_lit':
                    init_bvars_map[slot] = [int(el['value']) for el in bv['elements']]
                elif bv.get('kind') == 'lit_bytes':
                    lits = parsed_by_mode[mode]['parsed_bodies']['byte_literals']
                    init_bvars_map[slot] = list(lits[bv['name']][:bv['len']])
                elif bv.get('kind') == 'bytes_empty':
                    init_bvars_map[slot] = []
                else:
                    raise ValueError(f'Unsupported init bvar value: {bv}')
        sv_fn = 'fun i => ' + ''.join(f'if i = {sl} then {_lint(v)} else ' for sl, v in sorted(init_svars_map.items())) + '0'
        bv_fn = 'fun i => ' + ''.join(f'if i = {sl} then {_lbytes(bs)} else ' for sl, bs in sorted(init_bvars_map.items())) + '([] : Bytes)'
        c_init_name = f'cInitMachine_{tag}'
        t_tsort_stmt = (
            f'theorem {t_tsort} : ∀ i j, i < {num_timers} → j < {num_timers} → (cToIrTimerM i < cToIrTimerM j ↔ cModule_{tag}.timerNames.getD i "" < cModule_{tag}.timerNames.getD j "") := by\n'
            f'  intro i j hi hj\n'
            f'  have hi_c : ' + ' ∨ '.join(f'i = {k}' for k in range(num_timers)) + ' := by omega\n'
            f'  have hj_c : ' + ' ∨ '.join(f'j = {k}' for k in range(num_timers)) + ' := by omega\n'
            f'  rcases hi_c with ' + ' | '.join('rfl' for _ in range(num_timers)) + '; all_goals (rcases hj_c with ' + ' | '.join('rfl' for _ in range(num_timers)) + f'; all_goals (simp [cToIrTimerM, cModule_{tag}, List.getD_eq_getElem?_getD]; try decide))'
            if num_timers > 1 else
            f'theorem {t_tsort} : ∀ i j, i < {num_timers} → j < {num_timers} → (cToIrTimerM i < cToIrTimerM j ↔ cModule_{tag}.timerNames.getD i "" < cModule_{tag}.timerNames.getD j "") := by\n'
            f'  intro i j hi hj\n'
            f'  have : i = j := by omega\n'
            f'  subst this; simp'
        )
        t_tev_stmt = (
            f'theorem {t_tev} : ∀ ci, ci < {num_timers} → cModule_{tag}.timerEvents.getD ci 0 = Approved.model.timerEvents (cToIrTimerM ci) := by\n'
            f'  intro ci hci\n'
            f'  have h_c : ' + ' ∨ '.join(f'ci = {k}' for k in range(num_timers)) + ' := by omega\n'
            f'  rcases h_c with ' + ' | '.join('rfl' for _ in range(num_timers)) + '; all_goals rfl'
            if num_timers > 0 else
            f'theorem {t_tev} : ∀ ci, ci < 0 → cModule_{tag}.timerEvents.getD ci 0 = Approved.model.timerEvents (cToIrTimerM ci) := fun _ h => by omega'
        )

        # `timer_names_sorted`: proves `cToIrTimerM i < cToIrTimerM j ↔ timerNames[i] < timerNames[j]`
        lines.extend([
            f'def {c_init_name} : CExtMachine := {{',
            f'  state := {init_state}, nowMs := 0, svars := {sv_fn}, bvars := {bv_fn},',
            f'  active := fun _ => false, due := fun _ => 0 }}',
            '',
            f'theorem {t_cbe} (m m\' : CExtMachine) (env : CExtEnv) (err err\' : Int) (aidx nextSt : Nat) (emits : List CEmit)',
            f'    (hrun : evalExtRunAction cfg_{tag} cModule_{tag} m env err aidx nextSt = some (false, m\', emits, err\')) :',
            f'    emits = [] :=',
            f'  commit_before_emit_empty_on_err cfg_{tag} cModule_{tag} m m\' env err err\' aidx nextSt emits rfl hrun',
            '',
            f'theorem {t_due} : cModule_{tag}.dueGtStrict = true := rfl',
            f'theorem {t_tie} : cModule_{tag}.tieBreakLt = true := rfl',
            f'theorem {t_exp} : cModule_{tag}.expiringCancelsActive = true := rfl',
            '',
            t_tsort_stmt,
            '',
            t_tev_stmt,
            '',
            f'theorem {t_init} :',
            f'    ExtTimedStateRelM {c_init_name} Approved.initial ∧',
            f'    evalExtInvs cfg_{tag} cModule_{tag}.byteCap {c_init_name} emptyEnv FSA_OK cModule_{tag}.invariants = some (true, FSA_OK) := by',
            f'  refine ⟨?_, ?_⟩',
            f'  · refine ⟨rfl, rfl, by decide, ?_, ?_, by simp [Approved.initial], by simp [Approved.initial], by intro i hi ha; simp [{c_init_name}] at ha⟩',
            f'    · simp [{c_init_name}, Approved.initial, inI64, Int64Min, Int64Max]; try decide',
            f'    · simp [{c_init_name}, Approved.initial]',
            f'  · decide',
            '',
        ])
        for tn in (t_cbe, t_due, t_tie, t_exp, t_tsort, t_tev, t_init):
            _add_thm(tn)

        # `fsaNormExtEventArgs` ok lemma for external events
        def _unpack_args_lines(ind: str, krow: list[int], prefix: str = 'v', bprefix: str = 'b') -> list[str]:
            """Explicitly destruct `args` according to `krow`, substituting `args = [...]` everywhere."""
            if not krow:
                return [f'{ind}cases args with', f'{ind}| cons _ _ => exact False.elim hargs', f'{ind}| nil =>']
            out: list[str] = []
            for fi, k in enumerate(krow):
                out.append(f'{ind}cases args with')
                out.append(f'{ind}| nil => exact False.elim hargs')
                out.append(f'{ind}| cons a{fi} args =>')
                if k in (0, 1, 2):
                    out.append(f'{ind}  cases a{fi} with')
                    out.append(f'{ind}  | bytes _ => exact False.elim hargs')
                    out.append(f'{ind}  | int {prefix}{fi} =>')
                else:
                    out.append(f'{ind}  cases a{fi} with')
                    out.append(f'{ind}  | int _ => exact False.elim hargs')
                    out.append(f'{ind}  | bytes {bprefix}{fi} =>')
                ind = ind + '    '
            out.append(f'{ind}cases args with')
            out.append(f'{ind}| cons _ _ => exact False.elim hargs')
            out.append(f'{ind}| nil =>')
            return out

        ext_ev_ids = [ei for ei, orig in enumerate(ev_origin) if orig == 0]
        lines.extend([
            f'theorem fsaNorm_ext_ok_{tag} (ev : Nat) (args : List CExtVal) (fields : TypedIR.Values)',
            f'    (hev : ev ∈ Approved.model.externalEvents) (hargs : argsMatchesIR ev args fields) :',
            f'    fsaNormExtEventArgs cModule_{tag} (Int.ofNat ev) args = FSA_OK := by',
            f'  have hev_cases : ' + ' ∨ '.join(f'ev = {ei}' for ei in ext_ev_ids) + ' := by',
            f'    simpa [Approved.model] using hev',
            f'  rcases hev_cases with ' + ' | '.join(f'rfl' for _ in ext_ev_ids),
        ])
        for ei in ext_ev_ids:
            krow = ev_kinds[ei]
            if not krow:
                lines.append(f'  · cases args with | nil => rfl | cons _ _ => exact False.elim hargs')
            else:
                lines.append(f'  ·')
                ulines = _unpack_args_lines('    ', krow, prefix='x', bprefix='x')
                lines.extend(ulines)
                p_ind = '    ' + '    ' * len(krow) + '  '
                lines.append(f'{p_ind}simp only [argsMatchesIR] at hargs')
                chk_extra: list[str] = []
                for fi, k in enumerate(krow):
                    if k == 1:
                        lines.append(f'{p_ind}have _hb_{fi} : (x{fi} = 0 ∨ x{fi} = 1) := by omega')
                        chk_extra.append(f'_hb_{fi}')
                    elif k == 2:
                        lines.append(f'{p_ind}have _hs0_{fi} : 0 ≤ x{fi} := by omega')
                        lines.append(f'{p_ind}have _hs1_{fi} : x{fi} < 4294967296 := by omega')
                        chk_extra.extend([f'_hs0_{fi}', f'_hs1_{fi}'])
                    elif k == 3:
                        lines.append(f'{p_ind}have _hl_{fi} : ¬ x{fi}.length > {byte_cap} := by omega')
                        chk_extra.append(f'_hl_{fi}')
                lines.append(f'{p_ind}unfold fsaNormExtEventArgs cModule_{tag}')
                lines.append(f'{p_ind}have h1 : (Int.ofNat {ei} : Int) ≥ 0 := Int.natCast_nonneg _')
                lines.append(f'{p_ind}have h2 : ¬ (Int.ofNat {ei} : Int) ≥ Int.ofNat {num_events} := by decide')
                extra_simp = (', ' + ', '.join(chk_extra)) if chk_extra else ''
                lines.append(f'{p_ind}simp only [h1, h2, int_toNat_lit, List.getD_eq_getElem?_getD, List.length_cons, List.length_nil, FSA_OK, FSA_ERR_BYTE_CAP, FSA_ERR_INVALID_ARG, fsaNormExtEventArgs.chk, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceAdd, ne_eq, not_true_eq_false, false_or, or_false, and_self, ↓reduceIte, beq_iff_eq{extra_simp}]')
                lines.append(f'{p_ind}try (simp only [show ¬ (0 = (1 : Int)) by decide, or_true, true_or, ↓reduceIte])')
                lines.append(f'{p_ind}try rfl')
                lines.append(f'{p_ind}try (repeat (first | rfl | (rcases _hb_0 with rfl | rfl) | (simp only [show ((0 : Int) = 0) = True by decide, show ((1 : Int) = 1) = True by decide, or_true, true_or, ↓reduceIte])))')
                for fi, k in enumerate(krow):
                    if k == 1:
                        lines.append(f'{p_ind}try (rcases _hb_{fi} with rfl | rfl <;> simp [FSA_OK])')
        lines.append('')

        # Universal `pick_next_timer_refines_{tag}` and `next_due_ms_refines_{tag}` for ANY `num_timers ≥ 0`
        t_pick = f'pick_next_timer_refines_{tag}'
        t_ndue = f'next_due_ms_refines_{tag}'
        lines.extend([
            f'theorem {t_pick} (c : CExtMachine) (s : Snapshot) (hrel : ExtTimedStateRelM c s) :',
            f'    match nextTimer s with',
            f'    | none => evalExtPickNextTimer cModule_{tag} c true = -1',
            f'    | some te => evalExtPickNextTimer cModule_{tag} c true = Int.ofNat (irToCTimerM te.timer) ∧ c.due (irToCTimerM te.timer) = te.due :=',
            f'  evalExtPickNextTimer_perm_refines cModule_{tag} c s cToIrTimerM irToCTimerM {t_tie} timer_bij1 timer_bij2 {t_tsort}',
            f'    (fun te hte => let r := hrel.2.2.2.2.2.2.1 te hte; ⟨r.1, r.2.1, r.2.2.1⟩)',
            f'    (fun i hi ha => let ⟨te, hm, ht, hd, _⟩ := hrel.2.2.2.2.2.2.2 i hi ha; ⟨te, hm, ht, hd⟩)',
            f'    (nextTimer_none_imp_nil s) (nextTimer_optimal s)',
            '',
            f'theorem {t_ndue} (c : CExtMachine) (s : Snapshot) (hrel : ExtTimedStateRelM c s) :',
            f'    match nextTimer s with',
            f'    | none => evalExtNextDueMs cModule_{tag} c = -1',
            f'    | some te => evalExtNextDueMs cModule_{tag} c = te.due :=',
            f'  evalExtNextDueMs_perm_refines cModule_{tag} c s cToIrTimerM irToCTimerM timer_bij2',
            f'    (fun te hte => let r := hrel.2.2.2.2.2.2.1 te hte; ⟨r.1, r.2.1, r.2.2.1⟩)',
            f'    (fun i hi ha => let ⟨te, hm, ht, hd, _⟩ := hrel.2.2.2.2.2.2.2 i hi ha; ⟨te, hm, ht, hd⟩)',
            f'    (nextTimer_none_imp_nil s) (nextTimer_optimal s)',
            '',
        ])
        _add_thm(t_pick)
        _add_thm(t_ndue)

        # `evalExtInvs_{tag}_of_ir` is emitted right after `_emit_guard_eval_term` (below).
        parsed_m = parsed_by_mode[mode]
        pb_m = parsed_m['parsed_bodies']
        tb_m = parsed_m['tables']
        check_invs = _macro_int(parsed_m['build_config']['macros'], f'{pfx_u}_CHECK_INVARIANTS', 0) != 0
        _inv_insert_pos = len(lines)
        sv_unp = [
            f'  have hsv_{ci} : {_svar_prop_type(ci, gi)} := ' +
            ('hrel\'.2.2.2.1' if num_svars == 1 else
             ('hrel\'.2.2.2.1' + '.2' * ci + ('.1' if ci < num_svars - 1 else '')))
            for ci, gi in enumerate(svar_ir_slots)
        ]
        bv_unp = [
            f'  have hbv_{ci} : c.bvars {ci} = s.values.buffers {gi} ∧ (c.bvars {ci}).length ≤ {bvar_caps[ci]} := ' +
            ('hrel\'.2.2.2.2.1' if num_bvars == 1 else
             ('hrel\'.2.2.2.2.1' + '.2' * ci + ('.1' if ci < num_bvars - 1 else '')))
            for ci, gi in enumerate(bvar_ir_slots)
        ]
        all_rws_i = ', '.join([f'hsv_{ci}.1' for ci in range(num_svars)] + [f'hbv_{ci}.1' for ci in range(num_bvars)])
        _inv_block_lines: list[str] = [
            f'private theorem evalExtInvs_{tag}_of_ir (c : CExtMachine) (s : Snapshot)',
            f'    (hinv\' : invariantsHold Approved.model s = true)',
            f'    (hrel\' : ExtTimedStateRelM c s) :',
            f'    evalExtInvs cfg_{tag} cModule_{tag}.byteCap c emptyEnv FSA_OK cModule_{tag}.invariants = some (true, FSA_OK) := by',
        ]
        _inv_block_lines.extend(sv_unp + bv_unp)
        _use_fast_inv = False
        if hinv_extract_ok:
            n_invs = len(inv_list)
            _inv_block_lines.append(f'  rcases hinv_to_facts s hinv\' with {hinv_rcases_pat}')
            if not check_invs or n_invs == 0:
                _inv_block_lines.append(f'  simp only [evalExtInvs, evalExtI, evalExtB, FSA_OK, cfg_{tag}, cModule_{tag}, emptyEnv, Option.bind, Bind.bind, bind_ite_option, ite_some_eq, ite_pair_eq, ite_bne_zero_one_zero, ite_beq_zero_one_zero, option_match_ite{", " + all_rws_i if all_rws_i else ""}]')
                _inv_block_lines.append('  rfl')
            else:
                _use_fast_inv = bool(pb_m.get('check_inv_err'))
            _inv_block_lines.append('')
        else:
            n_invs = len(inv_list)
            if not check_invs or n_invs == 0:
                _inv_block_lines.extend([
                    f'  simp only [evalExtInvs, FSA_OK, cfg_{tag}, cModule_{tag}]',
                    '  rfl',
                    '',
                ])
            else:
                _inv_block_lines.extend([
                    f'  simp only [invariantsHold, Approved.model, {inv_ir_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context, eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge] at hinv\'',
                    f'  simp only [TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast] at hinv\'',
                    f'  try dsimp only [Value] at hinv\'',
                    f'  try simp only [decide_eq_true_elim, decide_eq_false_elim, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast] at hinv\'',
                    f'  simp only [evalExtInvs, evalExtI, evalExtB, FSA_OK, cfg_{tag}, cModule_{tag}, emptyEnv, Option.bind, Bind.bind, bind_ite_option, ite_some_eq, ite_pair_eq, ite_bne_zero_one_zero, ite_beq_zero_one_zero, option_match_ite{", " + all_rws_i if all_rws_i else ""}]',
                    f'  try simp only [ite_self, ite_one_zero_beq_zero, ite_one_zero_bne_zero, ite_one_zero_eq_zero, ite_one_zero_ne_zero, ite_zero_one_eq_zero, ite_eq_zero_iff, beq_iff_eq, bne_iff_ne, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, Bool.not_eq_true\', decide_eq_false_iff_not, decide_eq_true_eq, ge_iff_le, Int.ofNat_eq_natCast, ↓reduceIte]',
                    f'  try (revert hinv\'; simp only [Value, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, and_assoc, and_imp]; intros)',
                    f'  try simp only [ite_one_zero_beq_zero, ite_one_zero_bne_zero, ite_cond_one_zero_eq_zero, ite_cond_zero_eq_zero, ite_not_cond_zero_eq_zero, Bool.not_eq_true\', decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ge_iff_le, Int.ofNat_eq_natCast, Int.reduceEq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true, not_false_eq_true, Decidable.not_not, ↓reduceIte]',
                    f'  try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Int.ofNat_eq_natCast, ge_iff_le, Int.reduceEq] at *',
                    f'  try simp only [Value, ite_one_zero_beq_zero, ite_one_zero_bne_zero, ite_cond_one_zero_eq_zero, ite_cond_zero_eq_zero, ite_not_cond_zero_eq_zero, ite_self, ite_one_zero_eq_zero, ite_one_zero_ne_zero, ite_zero_one_eq_zero, ite_eq_zero_iff, Bool.not_eq_true\', decide_eq_true_any, decide_eq_false_any, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not, Int.ofNat_eq_natCast, ge_iff_le, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true, not_false_eq_true, Decidable.not_not, ↓reduceIte] at *',
                    f'  all_goals (try (first | rfl | omega | contradiction | (exact of_decide_eq_true (by assumption)) | (repeat (first | rfl | omega | contradiction | (split <;> (try (simp only [ite_cond_one_zero_eq_zero, ite_cond_zero_eq_zero, ite_not_cond_zero_eq_zero, Bool.not_eq_true\', decide_eq_true_any, decide_eq_false_any, decide_eq_true_eq, decide_eq_false_iff_not, Int.ofNat_eq_natCast, ge_iff_le, and_true, true_and, or_true, true_or, or_false, false_or, not_true, not_false_eq_true, Decidable.not_not, ↓reduceIte] at *; first | rfl | omega | contradiction | (exfalso; omega))))))))',
                    '',
                ])
        if not _use_fast_inv:
            lines.extend(_inv_block_lines)

        # Helper lemma: `guard_matches_ir_{tag}_{gidx}` for EVERY guard (so bucket proofs are instant!)
        n_guards = len(pb_m['eval_guard']['guards'])
        has_byte_cap_m = any(
            s['kind'] in ('if_append_bvar', 'append_bvar')
            for _acts in pb_m['run_action']['actions'].values()
            for s in _acts
        )
        helpers_g_all = pb_m['expr_helpers']
        guard_ov_set: set[int] = {
            gi for gi in range(n_guards)
            if _guard_may_overflow(pb_m['eval_guard']['guards'][gi], helpers_g_all)
        }
        risky_bucket_guards: set[int] = set()
        _se_bkt_g = tb_m['se_bkt']
        _bkt_rules_g = tb_m['bkt_rules']
        _bkt_off_g = tb_m['bkt_off']
        _bkt_len_g = tb_m['bkt_len']
        _rgidx_g = tb_m['rule_gidx']
        for _row in _se_bkt_g:
            for _bid in _row:
                if _bid >= 0:
                    _rl = _bkt_rules_g[_bkt_off_g[_bid]:_bkt_off_g[_bid] + _bkt_len_g[_bid]]
                    _gs = [_rgidx_g[_r] for _r in _rl]
                    if any(g in guard_ov_set for g in _gs):
                        risky_bucket_guards.update(_gs)
        # Map gidx -> representative rule index with that gidx
        gidx_to_rule: dict[int, int] = {}
        for ri, g in enumerate(tb_m['rule_gidx']):
            gidx_to_rule.setdefault(g, ri)

        def _emit_guard_eval_term(e: dict[str, Any], krow_g: list[int] | None = None, sc_init: list[str] | None = None, as_int: bool = False, as_bytes: bool = False) -> str:
            """Deterministically emit a bottom-up Lean proof term for a C guard AST node."""
            helpers_m = pb_m['expr_helpers']
            byte_lits_m = pb_m['byte_literals']
            _sc_counter = [0]
            def _fresh_sc() -> str:
                nm = f'_hsc_{_sc_counter[0]}'
                _sc_counter[0] += 1
                return nm
            def _sc_simp(sc_hyps: list[str]) -> str:
                if not sc_hyps:
                    return ''
                return f'simp only [Bool.and_eq_true, Bool.or_eq_false_iff, Bool.not_eq_true\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast, List.length_take, List.length_drop, byteSlice, argsToEnv, cModule_{tag}, List.getElem?_cons_zero, List.getElem?_cons_succ] at {" ".join(sc_hyps)} ⊢; '
            def _cap_pf(bx: dict[str, Any], sc_hyps: list[str]) -> str:
                k = bx['kind']
                if k == 'bvar':
                    return f'(by dsimp only [cModule_{tag}]; have := hbv_{bx["slot"]}.2; omega)'
                if k == 'ev_bytes':
                    return f'(by simp only [argsToEnv, cModule_{tag}, List.getElem?_cons_zero, List.getElem?_cons_succ]; omega)'
                if k in ('bytes_empty', 'lit_bytes'):
                    return f'(by dsimp only [cModule_{tag}]; simp; try decide)'
                if k == 'rt_slice':
                    return f'(by dsimp only [cModule_{tag}]; simp only [byteSlice, List.length_take, List.length_drop]; omega)'
                if k in ('pack8', 'pack16', 'pack32'):
                    return f'(by dsimp only [cModule_{tag}]; simp only [valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len]; omega)'
                if k == 'ite':
                    return f'(by dsimp only [cModule_{tag}]; {_sc_simp(sc_hyps)}simp only [apply_ite List.length, byteSlice, List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, fsaPack8_len, fsaPack16_len, fsaPack32_len, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]; first | omega | (split <;> omega))'
                if k in ('rt_concat', 'rt_csum'):
                    return f'(by dsimp only [cModule_{tag}]; simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons, List.length_nil, byteSlice, List.length_take, List.length_drop, valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, fsaPack8_len, fsaPack16_len, fsaPack32_len, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]; omega)'
                if k == 'helper_call':
                    return _cap_pf(helpers_m[bx['callee']]['expr'], sc_hyps)
                return f'(by dsimp only [cModule_{tag}]; {_sc_simp(sc_hyps)}omega)'
            def _i64_pf(ix: dict[str, Any], sc_hyps: list[str]) -> str:
                k = ix['kind']
                if k == 'int':
                    return '(by unfold inI64 Int64Min Int64Max; decide)'
                if k in ('fsa_rt_at', 'rt_at'):
                    return '(inI64_byteAt _ _)'
                if k == 'bytes_len':
                    return '(by simp only [argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast, int_toNat_lit, Int.reduceToNat, Int.toNat_natCast]; unfold inI64 Int64Min Int64Max at *; omega)'
                if k == 'trunc_u':
                    mod_v = int(ix['modulus'])
                    return f'(by have _ht := fsaTruncU_range {mod_v} _ (by decide); unfold inI64 Int64Min Int64Max; omega)'
                if k == 'binop' and ix.get('op') == 'shr' and ix['rhs'].get('kind') == 'int':
                    sh_v = int(ix['rhs']['value'])
                    if ix['lhs'].get('kind') == 'trunc_u':
                        mod_v = int(ix['lhs']['modulus'])
                        return f'(inI64_fsaShr_truncU {mod_v} _ {sh_v} (by decide) (by decide))'
                    if ix['lhs'].get('kind') in ('fsa_rt_at', 'rt_at'):
                        return f'(inI64_fsaShr_byteAt _ _ {sh_v})'
                if k == 'bit_and':
                    fn_r = 'inI64_fsaBitAndU32_of_le' if int(ix.get('width', 64)) == 32 else 'inI64_fsaBitAndU64_of_le'
                    if ix['rhs'].get('kind') == 'int' and 0 <= int(ix['rhs']['value']) <= (1 << 62):
                        rv = int(ix['rhs']['value'])
                        return f'({fn_r} _ {rv} {rv} (by decide) (by unfold Int64Max; decide))'
                if k == 'helper_call':
                    h_inner = helpers_m[ix['callee']]['expr']
                    if h_inner.get('kind') in ('fsa_rt_at', 'rt_at', 'bytes_len', 'int', 'trunc_u'):
                        return _i64_pf(h_inner, sc_hyps)
                return f'(by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}first | omega | ((try simp only [fsaShr_truncU_div] at *); (try simp only [fsaTruncU_emod, Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.ofNat_eq_natCast, show ((2 ^ 8 : Nat) : Int) = 256 by decide, show ((2 ^ 16 : Nat) : Int) = 65536 by decide, show ((2 ^ 24 : Nat) : Int) = 16777216 by decide] at *); (try unfold fsaShr at *); (try simp only [Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.ofNat_eq_natCast, show ((2 ^ 8 : Nat) : Int) = 256 by decide, show ((2 ^ 16 : Nat) : Int) = 65536 by decide, show ((2 ^ 24 : Nat) : Int) = 16777216 by decide] at *); first | omega | (repeat (first | omega | (have := fsa_byteAt_range _ _; omega) | (have := fsaTruncU_range 65536 _ (by decide); omega) | (have := fsaTruncU_range 256 _ (by decide); omega) | (have := fsaTruncU_range 4294967296 _ (by decide); omega)))))'
            def _b(x: dict[str, Any], sc_hyps: list[str]) -> str:
                k = x['kind']
                if k == 'bytes_empty':
                    return '(evalExtB_lit_eq ([] : Bytes))'
                if k == 'lit_bytes':
                    return f'(evalExtB_lit_eq {_lbytes(byte_lits_m[x["name"]][:x["len"]])})'
                if k == 'bvar':
                    return f'(evalExtB_bvar_eq {x["slot"]})'
                if k == 'ev_bytes':
                    return f'(evalExtB_evBytes_eq {x["slot"]})'
                if k == 'rt_slice':
                    return f'(evalExtB_rtSlice_eq {_b(x["arg"], sc_hyps)} {_i(x["offset"], sc_hyps)} {_i(x["count"], sc_hyps)} {_cap_pf(x["arg"], sc_hyps)})'
                if k == 'pack8':
                    return f'(evalExtB_pack8_eq {_i(x["arg"], sc_hyps)})'
                if k == 'pack16':
                    return f'(evalExtB_pack16_eq {_i(x["arg"], sc_hyps)})'
                if k == 'pack32':
                    return f'(evalExtB_pack32_eq {_i(x["arg"], sc_hyps)})'
                if k == 'ite':
                    h1 = _fresh_sc(); h2 = _fresh_sc()
                    return f'(evalExtB_iteB_sc {_p(x["cond"], sc_hyps)} (fun {h1} => {_b(x["then"], sc_hyps + [h1])}) (fun {h2} => {_b(x["else"], sc_hyps + [h2])}))'
                if k == 'rt_concat':
                    bl = 'evalExtBList_nil'
                    for pt in reversed(x['parts']):
                        bl = f'(evalExtBList_cons {_b(pt, sc_hyps)} {bl})'
                    return f'(evalExtB_concatv_eq {bl} {_cap_pf(x, sc_hyps)})'
                if k == 'helper_call':
                    return _b(helpers_m[x['callee']]['expr'], sc_hyps)
                raise ValueError(f'Unsupported byte expr in guard term: {x}')
            def _guard_br_facts(node: Any) -> str:
                brs: list[str] = []
                def _walk_g(nd: Any) -> None:
                    if not isinstance(nd, dict):
                        return
                    nk = nd.get('kind', '')
                    if nk == 'helper_call' and nd.get('callee') in helpers_m:
                        _walk_g(helpers_m[nd['callee']]['expr'])
                        return
                    if nk in ('fsa_rt_u32be', 'rt_u32be', 'fsa_rt_u16be', 'rt_u16be', 'fsa_rt_at', 'rt_at'):
                        span = 4 if 'u32be' in nk else (2 if 'u16be' in nk else 1)
                        off_n = nd.get('offset')
                        arg_n = nd.get('arg')
                        if isinstance(off_n, dict) and off_n.get('kind') == 'int' and isinstance(arg_n, dict):
                            ov = int(off_n['value'])
                            ak = arg_n.get('kind')
                            bt = None
                            if ak == 'ev_bytes':
                                bt = f'b{arg_n["slot"]}'
                            elif ak == 'bvar':
                                bt = f'(s.values.buffers {bvar_ir_slots[int(arg_n["slot"])]})'
                            if bt is not None:
                                for j in range(span):
                                    brs.append(f'have := fsa_byteAt_range {bt} {ov + j}; ')
                    for vv in nd.values():
                        if isinstance(vv, dict):
                            _walk_g(vv)
                        elif isinstance(vv, list):
                            for it in vv:
                                _walk_g(it)
                _walk_g(node)
                return ''.join(dict.fromkeys(brs))
            def _i(x: dict[str, Any], sc_hyps: list[str]) -> str:
                k = x['kind']
                if k == 'int':
                    return f'(evalExtI_lit_eq {_lint(x["value"])})'
                if k == 'state_var':
                    return f'(evalExtI_svar_eq {x["slot"]})'
                if k == 'ev_i64':
                    return f'(evalExtI_evInt_eq {x["slot"]})'
                if k == 'bytes_len':
                    return f'(evalExtI_bytesLen_eq {_b(x["arg"], sc_hyps)})'
                if k in ('fsa_rt_at', 'rt_at'):
                    return f'(evalExtI_rtAt_eq {_b(x["arg"], sc_hyps)} {_i(x["offset"], sc_hyps)} {_cap_pf(x["arg"], sc_hyps)})'
                if k in ('fsa_rt_u16be', 'rt_u16be'):
                    return f'(evalExtI_rtU16be_eq {_b(x["arg"], sc_hyps)} {_i(x["offset"], sc_hyps)} {_cap_pf(x["arg"], sc_hyps)} (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}omega))'
                if k in ('fsa_rt_u32be', 'rt_u32be'):
                    return f'(evalExtI_rtU32be_eq {_b(x["arg"], sc_hyps)} {_i(x["offset"], sc_hyps)} {_cap_pf(x["arg"], sc_hyps)} (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}omega) (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}omega) (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}omega))'
                if k == 'rt_arith' and x['op'] == 'add':
                    return f'(evalExtI_rtAdd_eq {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)} (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}omega))'
                if k == 'rt_arith' and x['op'] == 'sub':
                    return f'(evalExtI_rtSub_eq {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)} (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}omega))'
                if k == 'rt_arith' and x['op'] == 'mul':
                    return f'(evalExtI_rtMul_eq {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)} {_i64_pf(x["lhs"], sc_hyps)} {_i64_pf(x["rhs"], sc_hyps)} (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}omega))'
                if k == 'binop' and x['op'] == 'add':
                    _gb = _guard_br_facts(x)
                    return f'(evalExtI_add_eq {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)} {_i64_pf(x["lhs"], sc_hyps)} {_i64_pf(x["rhs"], sc_hyps)} (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}{_gb}first | omega | (constructor <;> omega)))'
                if k == 'binop' and x['op'] == 'sub':
                    _gb = _guard_br_facts(x)
                    _rx = x.get('rhs', {})
                    if isinstance(_rx, dict) and _rx.get('kind') == 'bit_and' and isinstance(_rx.get('rhs'), dict) and _rx['rhs'].get('kind') == 'int':
                        _rv = int(_rx['rhs']['value'])
                        if _rv >= 0:
                            _bw = '32' if int(_rx.get('width', 64)) == 32 else '64'
                            _ls_s = f'(by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}{_gb}try simp only [argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast, int_toNat_lit, Int.reduceToNat, Int.toNat_natCast]; omega)'
                            return f'(evalExtI_sub_eq {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)} {_i64_pf(x["lhs"], sc_hyps)} {_i64_pf(x["rhs"], sc_hyps)} (inI64_sub_of_nonneg_bitAnd{_bw} _ _ {_rv} {_ls_s} {_ls_s} (by decide) (by unfold Int64Max; decide)))'
                    return f'(evalExtI_sub_eq {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)} {_i64_pf(x["lhs"], sc_hyps)} {_i64_pf(x["rhs"], sc_hyps)} (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}{_gb}(try simp only [argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast, int_toNat_lit, Int.reduceToNat, Int.toNat_natCast]); first | omega | (constructor <;> (first | omega | (have := fsa_byteAt_range _ _; omega))) | ((try simp only [fsaShr_truncU_div] at *); (try simp only [fsaTruncU_emod, Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.ofNat_eq_natCast, show ((2 ^ 8 : Nat) : Int) = 256 by decide, show ((2 ^ 16 : Nat) : Int) = 65536 by decide, show ((2 ^ 24 : Nat) : Int) = 16777216 by decide] at *); (try unfold fsaShr at *); (try simp only [Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.ofNat_eq_natCast, show ((2 ^ 8 : Nat) : Int) = 256 by decide, show ((2 ^ 16 : Nat) : Int) = 65536 by decide, show ((2 ^ 24 : Nat) : Int) = 16777216 by decide] at *); first | omega | (constructor <;> omega))))'
                if k == 'binop' and x['op'] == 'mul':
                    _gb = _guard_br_facts(x)
                    return f'(evalExtI_mul_eq {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)} {_i64_pf(x["lhs"], sc_hyps)} {_i64_pf(x["rhs"], sc_hyps)} (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}{_gb}(try simp only [argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast, int_toNat_lit, Int.reduceToNat, Int.toNat_natCast]); first | omega | (constructor <;> (first | omega | (have := fsa_byteAt_range _ _; omega))) | ((try simp only [fsaShr_truncU_div] at *); (try simp only [fsaTruncU_emod, Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.ofNat_eq_natCast, show ((2 ^ 8 : Nat) : Int) = 256 by decide, show ((2 ^ 16 : Nat) : Int) = 65536 by decide, show ((2 ^ 24 : Nat) : Int) = 16777216 by decide] at *); (try unfold fsaShr at *); (try simp only [Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.ofNat_eq_natCast, show ((2 ^ 8 : Nat) : Int) = 256 by decide, show ((2 ^ 16 : Nat) : Int) = 65536 by decide, show ((2 ^ 24 : Nat) : Int) = 16777216 by decide] at *); first | omega | (constructor <;> omega))))'
                if k == 'unary' and x['op'] == 'neg':
                    return f'(evalExtI_neg_eq {_i(x["arg"], sc_hyps)} (by unfold inI64 Int64Min Int64Max at *; {_sc_simp(sc_hyps)}omega))'
                if k == 'min':
                    return f'(evalExtI_min_eq {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)})'
                if k == 'trunc_u':
                    return f'(evalExtI_truncU_eq {int(x["modulus"])} {_i(x["arg"], sc_hyps)})'
                if k == 'bit_and':
                    fn = 'evalExtI_bitAndU32_eq' if int(x.get('width', 64)) == 32 else 'evalExtI_bitAndU64_eq'
                    return f'({fn} {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)})'
                if k == 'binop' and x['op'] == 'shr' and x['rhs'].get('kind') == 'int':
                    return f'(evalExtI_shr_eq {int(x["rhs"]["value"])} {_i(x["lhs"], sc_hyps)})'
                if k == 'binop' and x['op'] == 'shl' and x['rhs'].get('kind') == 'int':
                    return f'(evalExtI_shl_eq {int(x["rhs"]["value"])} {_i(x["lhs"], sc_hyps)})'
                if k == 'binop' and x['op'] == 'bit_or':
                    return f'(evalExtI_bitOr_eq {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)})'
                if k == 'rt_csum':
                    bl = 'evalExtBList_nil'
                    for pt in reversed(x['parts']):
                        bl = f'(evalExtBList_cons {_b(pt, sc_hyps)} {bl})'
                    return f'(evalExtI_rtCsumv_eq {bl} {_cap_pf(x, sc_hyps)})'
                if k == 'fsa_rt_csum':
                    return f'(evalExtI_rtCsum_eq {_b(x["arg"], sc_hyps)} {_cap_pf(x["arg"], sc_hyps)})'
                def _i_seq(nd_: dict[str, Any], sh_: list[str]) -> str:
                    if nd_['kind'] == 'state_var':
                        return f'(by rw [← hsv_{nd_["slot"]}.1]; exact evalExtI_svar_eq {nd_["slot"]})'
                    if nd_['kind'] == 'ev_i64' and krow_g is not None and int(nd_['slot']) < len(krow_g) and krow_g[int(nd_['slot'])] == 2:
                        sl_ = int(nd_['slot'])
                        return f'(show evalExtI _ _ _ _ FSA_OK (.evInt {int(nd_["slot"])}) = some (Int.ofNat (fields.sequences {int(nd_["slot"])}).val, FSA_OK) from by simp only [evalExtI, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]; exact congrArg (fun x => some (x, FSA_OK)) (by simp only [hargs]))'
                    return _i(nd_, sh_)
                if k == 'fsa_seq_lt':
                    return f'(evalExtI_seqLt_eq {_i_seq(x["lhs"], sc_hyps)} {_i_seq(x["rhs"], sc_hyps)})'
                if k == 'fsa_seq_le':
                    return f'(evalExtI_seqLe_eq {_i_seq(x["lhs"], sc_hyps)} {_i_seq(x["rhs"], sc_hyps)})'
                if k == 'fsa_seq_comparable':
                    return f'(evalExtI_seqComparable_eq {_i_seq(x["lhs"], sc_hyps)} {_i_seq(x["rhs"], sc_hyps)})'
                if k == 'fsa_seq_add':
                    return f'(evalExtI_seqAdd_eq {_i_seq(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)})'
                if k == 'fsa_seq_dist':
                    return f'(evalExtI_seqDist_eq {_i_seq(x["lhs"], sc_hyps)} {_i_seq(x["rhs"], sc_hyps)})'
                if k == 'ite':
                    h1 = _fresh_sc(); h2 = _fresh_sc()
                    return f'(evalExtI_ite_int_sc {_p(x["cond"], sc_hyps)} (fun {h1} => {_i(x["then"], sc_hyps + [h1])}) (fun {h2} => {_i(x["else"], sc_hyps + [h2])}))'
                if k == 'helper_call':
                    h = helpers_m[x['callee']]
                    inner = _i(h['expr'], sc_hyps)
                    if h['memo_slot'] is not None:
                        return f'(evalExtI_memo_int {h["memo_slot"]} {inner})'
                    return inner
                raise ValueError(f'Unsupported int expr in guard term: {x}')
            def _p(x: dict[str, Any], sc_hyps: list[str]) -> str:
                k = x['kind']
                if k == 'int' and x['value'] == 1:
                    return 'evalExtI_lit_true'
                if k == 'state_var':
                    return f'(evalExtI_svar_bool {x["slot"]} hsv_{x["slot"]}.1)'
                if k == 'ev_i64':
                    sl = int(x['slot'])
                    if krow_g is not None and sl < len(krow_g) and krow_g[sl] == 1:
                        return f'(evalExtI_evInt_bool (pb := fields.booleans {sl}) {sl} (by simp [argsToEnv, hargs]))'
                    return f'(evalExtI_evInt_bool {sl} (by simp [argsToEnv, hargs]))'
                if k == 'unary' and x['op'] == 'not':
                    return f'(evalExtI_not_bool {_p(x["arg"], sc_hyps)})'
                if k == 'binop':
                    op = x['op']
                    if op == 'and':
                        hn = _fresh_sc()
                        return f'(evalExtI_and_bool_sc {_p(x["lhs"], sc_hyps)} (fun {hn} => {_p(x["rhs"], sc_hyps + [hn])}))'
                    if op == 'or':
                        hn = _fresh_sc()
                        return f'(evalExtI_or_bool_sc {_p(x["lhs"], sc_hyps)} (fun {hn} => {_p(x["rhs"], sc_hyps + [hn])}))'
                    if op in ('eq', 'ne', 'le', 'ge', 'lt', 'gt'):
                        return f'(evalExtI_{op}_bool {_i(x["lhs"], sc_hyps)} {_i(x["rhs"], sc_hyps)})'
                if k == 'slice_eq':
                    return f'(evalExtI_sliceEq_bool {_b(x["lhs"], sc_hyps)} {_b(x["rhs"], sc_hyps)})'
                def _i_seq_p(nd_: dict[str, Any], sh_: list[str]) -> str:
                    if nd_['kind'] == 'state_var':
                        return f'(by rw [← hsv_{nd_["slot"]}.1]; exact evalExtI_svar_eq {nd_["slot"]})'
                    if nd_['kind'] == 'ev_i64' and krow_g is not None and int(nd_['slot']) < len(krow_g) and krow_g[int(nd_['slot'])] == 2:
                        return f'(show evalExtI _ _ _ _ FSA_OK (.evInt {int(nd_["slot"])}) = some (Int.ofNat (fields.sequences {int(nd_["slot"])}).val, FSA_OK) from by simp only [evalExtI, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]; exact congrArg (fun x => some (x, FSA_OK)) (by simp only [hargs]))'
                    return _i(nd_, sh_)
                if k == 'fsa_seq_lt':
                    return f'(evalExtI_seqLt_eq {_i_seq_p(x["lhs"], sc_hyps)} {_i_seq_p(x["rhs"], sc_hyps)})'
                if k == 'fsa_seq_le':
                    return f'(evalExtI_seqLe_eq {_i_seq_p(x["lhs"], sc_hyps)} {_i_seq_p(x["rhs"], sc_hyps)})'
                if k == 'fsa_seq_comparable':
                    return f'(evalExtI_seqComparable_eq {_i_seq_p(x["lhs"], sc_hyps)} {_i_seq_p(x["rhs"], sc_hyps)})'
                if k == 'ite':
                    h1 = _fresh_sc(); h2 = _fresh_sc()
                    return f'(evalExtI_ite_bool_sc {_p(x["cond"], sc_hyps)} (fun {h1} => {_p(x["then"], sc_hyps + [h1])}) (fun {h2} => {_p(x["else"], sc_hyps + [h2])}))'
                if k == 'helper_call':
                    h = helpers_m[x['callee']]
                    inner = _p(h['expr'], sc_hyps)
                    if h['memo_slot'] is not None:
                        return f'(evalExtI_memo_bool {h["memo_slot"]} {inner})'
                    return inner
                raise ValueError(f'Unsupported bool expr in guard term: {x}')
            if as_bytes:
                return (_b(e, list(sc_init or [])), _cap_pf(e, list(sc_init or [])))  # type: ignore[return-value]
            return _i(e, list(sc_init or [])) if as_int else _p(e, list(sc_init or []))

        def _emit_guard_err_ex_term_b(e: dict[str, Any], krow_g: list[int] | None = None) -> str:
            return _emit_guard_err_ex_term(e, krow_g=krow_g, as_bytes=True)

        def _emit_guard_err_ex_term(e: dict[str, Any], krow_g: list[int] | None = None, as_bytes: bool = False) -> str:
            helpers_m = pb_m['expr_helpers']
            byte_cap_int = _macro_int(parsed_by_mode[mode]['build_config']['macros'], f'{parsed_by_mode[mode]["module_prefix"].upper()}_BYTE_CAP', int(pb_m.get('byte_cap', model.get('byte_cap', 64))))
            byte_lits_m = pb_m['byte_literals']
            def _eb(x: dict[str, Any]) -> str:
                k = x['kind']
                if k == 'bytes_empty': return '(evalExtB_lit_err ([] : Bytes))'
                if k == 'lit_bytes': return f'(evalExtB_lit_err {_lbytes(byte_lits_m[x["name"]][:x["len"]])})'
                if k == 'bvar': return f'(evalExtB_bvar_err {x["slot"]})'
                if k == 'ev_bytes': return f'(evalExtB_evBytes_err {x["slot"]})'
                if k == 'rt_slice': return f'(evalExtB_rtSlice_err hne {_eb(x["arg"])} {_ei(x["offset"])} {_ei(x["count"])})'
                if k == 'ite': return f'(evalExtB_iteB_err {_ei(x["cond"])} {_eb(x["then"])} {_eb(x["else"])})'
                if k == 'pack8': return f'(Exists.elim {_ei(x["arg"])} (fun _ h => ⟨_, by unfold evalExtB; rw [h]⟩))'
                if k == 'pack16': return f'(Exists.elim {_ei(x["arg"])} (fun _ h => ⟨_, by unfold evalExtB; rw [h]⟩))'
                if k == 'pack32': return f'(Exists.elim {_ei(x["arg"])} (fun _ h => ⟨_, by unfold evalExtB; rw [h]⟩))'
                if k == 'rt_concat':
                    bl = 'evalExtBList_nil_err'
                    for pt in reversed(x['parts']):
                        bl = f'(evalExtBList_cons_err {_eb(pt)} {bl})'
                    return f'(evalExtB_concatv_err hne {bl})'
                if k == 'helper_call': return _eb(helpers_m[x['callee']]['expr'])
                raise ValueError(f'Unsupported guard err byte expr: {x}')
            def _eb_bd(bx: dict[str, Any]) -> tuple[str, int]:
                k = bx['kind']
                if k == 'bytes_empty': return ('(evalExtB_err_bd_lit ([] : Bytes))', 0)
                if k == 'bvar':
                    sl = int(bx['slot'])
                    return (f'(evalExtB_err_bd_bvar {sl} hbv_{sl}.2)', bvar_caps[sl])
                if k == 'ev_bytes':
                    sl = int(bx['slot'])
                    return (f'(evalExtB_err_bd_evBytes {sl} (hi := {byte_cap_int}) (by simp only [argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]; have := hargs; omega))', byte_cap_int)
                if k == 'rt_slice':
                    return (f'(evalExtB_rtSlice_err_bd hne {_eb(bx["arg"])} {_ei(bx["offset"])} {_ei(bx["count"])})', byte_cap_int)
                if k == 'ite':
                    tt, thi = _eb_bd(bx['then'])
                    ft, fhi = _eb_bd(bx['else'])
                    mhi = max(thi, fhi)
                    return (
                        f'(by rcases {_ei(bx["cond"])} with ⟨vc, hcv⟩; unfold evalExtB; rw [hcv]; dsimp only [Option.bind, Bind.bind]; split; exact Exists.imp (fun _ h => ⟨h.1, by omega⟩) {tt}; exact Exists.imp (fun _ h => ⟨h.1, by omega⟩) {ft})',
                        mhi,
                    )
                if k == 'helper_call':
                    return _eb_bd(helpers_m[bx['callee']]['expr'])
                raise ValueError(f'Unsupported guard err_bd byte expr: {bx}')
            def _ei_bd(ix: dict[str, Any]) -> tuple[str, int, int]:
                k = ix['kind']
                if k == 'int':
                    v = int(ix['value'])
                    return (f'(evalExtI_lit_err_bd {_lint(v)})', v, v)
                if k == 'bytes_len':
                    bt, hi = _eb_bd(ix['arg'])
                    return (f'(evalExtI_bytesLen_err_bd {bt})', 0, hi)
                if k == 'trunc_u':
                    mod_ = int(ix['modulus'])
                    return (f'(evalExtI_truncU_err_bd {mod_} (by decide) {_ei(ix["arg"])})', 0, mod_ - 1)
                if k == 'binop' and ix['op'] == 'shr' and ix['rhs'].get('kind') == 'int':
                    sh_v = int(ix['rhs']['value'])
                    lt, llo, lhi = _ei_bd(ix['lhs'])
                    return (
                        f'(evalExtI_shr_err_bd (sh := {sh_v}) {lt} (by omega))',
                        max(0, llo >> sh_v) if llo >= 0 else llo,
                        lhi >> sh_v if lhi >= 0 else lhi,
                    )
                if k == 'bit_and':
                    rt, rlo, rhi = _ei_bd(ix['rhs'])
                    fn = 'evalExtI_bitAndU32_err_bd' if int(ix.get('width', 64)) == 32 else 'evalExtI_bitAndU64_err_bd'
                    return (f'({fn} {_ei(ix["lhs"])} {rt} (by decide))', 0, rhi)
                if k == 'binop' and ix['op'] == 'sub':
                    lt, llo, lhi = _ei_bd(ix['lhs'])
                    rt, rlo, rhi = _ei_bd(ix['rhs'])
                    return (f'(evalExtI_subE_err_bd {lt} {rt} (by (try dsimp only [cModule_{tag}]); unfold inI64 Int64Min Int64Max; decide) (by (try dsimp only [cModule_{tag}]); unfold inI64 Int64Min Int64Max; decide) (by (try dsimp only [cModule_{tag}]); unfold inI64 Int64Min Int64Max; decide))', llo - rhi, lhi - rlo)
                if k in ('fsa_rt_at', 'rt_at'):
                    return (f'(evalExtI_rtAt_err_bd hne {_eb(ix["arg"])} {_ei(ix["offset"])})', 0, 255)
                if k in ('fsa_rt_u16be', 'rt_u16be'):
                    return (f'(evalExtI_rtU16be_err_bd hne {_eb(ix["arg"])} {_ei(ix["offset"])})', 0, 65535)
                if k in ('fsa_rt_u32be', 'rt_u32be'):
                    return (f'(evalExtI_rtU32be_err_bd hne {_eb(ix["arg"])} {_ei(ix["offset"])})', 0, 4294967295)
                if k == 'binop' and ix['op'] == 'mul':
                    lt, llo, lhi = _ei_bd(ix['lhs'])
                    rt, rlo, rhi = _ei_bd(ix['rhs'])
                    return (f'(evalExtI_mulE_err_bd_nn {lt} {rt} (by decide) (by decide) (by unfold Int64Max; decide) (by unfold Int64Max; decide) (by unfold Int64Max; decide))', 0, lhi * rhi)
                if k == 'binop' and ix['op'] == 'add':
                    lt, llo, lhi = _ei_bd(ix['lhs'])
                    rt, rlo, rhi = _ei_bd(ix['rhs'])
                    return (f'(evalExtI_addE_err_bd {lt} {rt} (by (try dsimp only [cModule_{tag}]); unfold inI64 Int64Min Int64Max; decide) (by (try dsimp only [cModule_{tag}]); unfold inI64 Int64Min Int64Max; decide) (by (try dsimp only [cModule_{tag}]); unfold inI64 Int64Min Int64Max; decide))', llo + rlo, lhi + rhi)
                if k in ('fsa_seq_dist', 'fsa_seq_add'):
                    fn_ = 'fsaSeqDist' if k == 'fsa_seq_dist' else 'fsaSeqAdd'
                    return (
                        f'(by rcases {_ei(ix["lhs"])} with ⟨vl, hl⟩; rcases {_ei(ix["rhs"])} with ⟨vr, hr⟩; refine ⟨{fn_} vl vr, by unfold evalExtI; rw [hl]; dsimp only [Option.bind, Bind.bind]; rw [hr]; rfl, by unfold {fn_}; omega, by unfold {fn_}; omega⟩)',
                        0, 4294967295,
                    )
                if k in ('fsa_seq_lt', 'fsa_seq_le', 'fsa_seq_comparable'):
                    fn_ = {'fsa_seq_lt': 'fsaSeqLt', 'fsa_seq_le': 'fsaSeqLe', 'fsa_seq_comparable': 'fsaSeqComparable'}[k]
                    return (
                        f'(by rcases {_ei(ix["lhs"])} with ⟨vl, hl⟩; rcases {_ei(ix["rhs"])} with ⟨vr, hr⟩; refine ⟨{fn_} vl vr, by unfold evalExtI; rw [hl]; dsimp only [Option.bind, Bind.bind]; rw [hr]; rfl, by unfold {fn_}; split <;> omega, by unfold {fn_}; split <;> omega⟩)',
                        0, 1,
                    )
                if k == 'min':
                    lt, llo, lhi = _ei_bd(ix['lhs'])
                    rt, rlo, rhi = _ei_bd(ix['rhs'])
                    return (
                        f'(by rcases {lt} with ⟨vl, hl, hll, hlr⟩; rcases {rt} with ⟨vr, hr, hrl, hrr⟩; refine ⟨fsaMin vl vr, by unfold evalExtI; rw [hl]; dsimp only [Option.bind, Bind.bind]; rw [hr]; rfl, by unfold fsaMin; split <;> omega, by unfold fsaMin; split <;> omega⟩)',
                        min(llo, rlo), min(lhi, rhi),
                    )
                if k == 'ite':
                    tt, tlo, thi = _ei_bd(ix['then'])
                    ft, flo, fhi = _ei_bd(ix['else'])
                    if tlo == flo and thi == fhi:
                        return (f'(evalExtI_iteE_err_bd {_ei(ix["cond"])} {tt} {ft})', tlo, thi)
                    lo_m, hi_m = min(tlo, flo), max(thi, fhi)
                    return (
                        f'(evalExtI_iteE_err_bd {_ei(ix["cond"])} '
                        f'(Exists.imp (fun _ h => ⟨h.1, by omega, by omega⟩) {tt}) '
                        f'(Exists.imp (fun _ h => ⟨h.1, by omega, by omega⟩) {ft}))',
                        lo_m, hi_m,
                    )
                if k == 'helper_call':
                    return _ei_bd(helpers_m[ix['callee']]['expr'])
                raise ValueError(f'Unsupported guard err_bd int expr: {ix}')
            def _ei(x: dict[str, Any]) -> str:
                k = x['kind']
                if k == 'int': return f'(evalExtI_lit_err {_lint(x["value"])})'
                if k == 'state_var': return f'(evalExtI_svar_err {x["slot"]})'
                if k == 'ev_i64': return f'(evalExtI_evInt_err {x["slot"]})'
                if k == 'bytes_len': return f'(evalExtI_bytesLen_err {_eb(x["arg"])})'
                if k == 'min': return f'(evalExtI_min_err {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'unary' and x['op'] == 'not': return f'(evalExtI_notE_err {_ei(x["arg"])})'
                if k == 'rt_arith' and x['op'] == 'add': return f'(evalExtI_rtAdd_err_any hne {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'rt_arith' and x['op'] == 'sub': return f'(evalExtI_rtSub_err_any hne {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'rt_arith' and x['op'] == 'mul': return f'(evalExtI_rtMul_err hne {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'binop' and x['op'] == 'and': return f'(evalExtI_andE_err {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'binop' and x['op'] == 'or': return f'(evalExtI_orE_err {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'binop' and x['op'] in ('eq', 'ne', 'lt', 'le', 'gt', 'ge'):
                    proj = {'eq': '.1', 'ne': '.2.1', 'lt': '.2.2.1', 'le': '.2.2.2.1', 'gt': '.2.2.2.2.1', 'ge': '.2.2.2.2.2'}[x['op']]
                    return f'((evalExtI_cmp_err {_ei(x["lhs"])} {_ei(x["rhs"])}){proj})'
                if k in ('fsa_rt_at', 'rt_at'):
                    return f'(Exists.imp (fun _ h => h.1) (evalExtI_rtAt_err_bd hne {_eb(x["arg"])} {_ei(x["offset"])}))'
                if k in ('fsa_rt_u16be', 'rt_u16be'):
                    return f'(Exists.imp (fun _ h => h.1) (evalExtI_rtU16be_err_bd hne {_eb(x["arg"])} {_ei(x["offset"])}))'
                if k in ('fsa_rt_u32be', 'rt_u32be'):
                    return f'(Exists.imp (fun _ h => h.1) (evalExtI_rtU32be_err_bd hne {_eb(x["arg"])} {_ei(x["offset"])}))'
                if k == 'ite':
                    return f'(evalExtI_iteE_err {_ei(x["cond"])} {_ei(x["then"])} {_ei(x["else"])})'
                if k == 'binop' and x['op'] in ('sub', 'add', 'mul'):
                    bt, _, _ = _ei_bd(x)
                    return f'(Exists.imp (fun _ h => h.1) {bt})'
                if k == 'rt_csum':
                    bl = 'evalExtBList_nil_err'
                    for pt in reversed(x['parts']):
                        bl = f'(evalExtBList_cons_err {_eb(pt)} {bl})'
                    return f'(evalExtI_rtCsumv_err hne {bl})'
                if k == 'fsa_seq_add':
                    return f'(evalExtI_seqAdd_err {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'fsa_seq_dist':
                    return f'(evalExtI_seqDist_err {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'fsa_seq_lt':
                    return f'(evalExtI_seqLt_err {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'fsa_seq_le':
                    return f'(evalExtI_seqLe_err {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'fsa_seq_comparable':
                    return f'(evalExtI_seqCmp_err {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'binop' and x['op'] == 'bit_or':
                    return f'(evalExtI_bitOr_err {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'bit_and':
                    fn = 'evalExtI_bitAndU32_err' if int(x.get('width', 64)) == 32 else 'evalExtI_bitAndU64_err'
                    return f'({fn} {_ei(x["lhs"])} {_ei(x["rhs"])})'
                if k == 'trunc_u':
                    return f'(evalExtI_truncU_err {int(x["modulus"])} {_ei(x["arg"])})'
                if k == 'binop' and x['op'] == 'shr' and x['rhs'].get('kind') == 'int':
                    return f'(evalExtI_shr_err {int(x["rhs"]["value"])} {_ei(x["lhs"])})'
                if k == 'binop' and x['op'] == 'shl' and x['rhs'].get('kind') == 'int':
                    return f'(evalExtI_shl_err {int(x["rhs"]["value"])} {_ei(x["lhs"])})'
                if k == 'slice_eq': return f'(evalExtI_sliceEq_err {_eb(x["lhs"])} {_eb(x["rhs"])})'
                if k == 'helper_call':
                    h = helpers_m[x['callee']]
                    inner = _ei(h['expr'])
                    if h['memo_slot'] is not None:
                        return f'(evalExtI_memo_err {h["memo_slot"]} {inner})'
                    return inner
                raise ValueError(f'Unsupported guard err int expr: {x}')
            return _eb(e) if as_bytes else _ei(e)

        def _emit_guard_ok_or_ov_term(e: dict[str, Any], krow_g: list[int] | None = None) -> str:
            helpers_m = pb_m['expr_helpers']
            _ov_sc = [0]
            def _fsc() -> str:
                nm = f'_hovsc_{_ov_sc[0]}'; _ov_sc[0] += 1; return nm
            def _err_i(x: dict[str, Any]) -> str:
                return f'(fun _err hne => {_emit_guard_err_ex_term(x, krow_g=krow_g)})'
            def _err_b(x: dict[str, Any]) -> str:
                return f'(fun _err hne => {_emit_guard_err_ex_term_b(x, krow_g=krow_g)})'
            def _ov_b(x: dict[str, Any], sc_hyps: list[str]) -> str:
                if not _guard_may_overflow(x, helpers_m):
                    bt_s, _ = _emit_guard_eval_term(x, krow_g, sc_hyps, as_bytes=True)  # type: ignore[misc]
                    return f'(evalBOkOrOv_of_ok {bt_s})'
                k = x['kind']
                if k == 'helper_call':
                    return _ov_b(helpers_m[x['callee']]['expr'], sc_hyps)
                if k == 'rt_slice':
                    cap_s = f'(by dsimp only [cModule_{tag}]; simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons, List.length_nil, byteSlice, List.length_take, List.length_drop, valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]; omega)'
                    if not _guard_may_overflow(x['arg'], helpers_m):
                        _, cap_s = _emit_guard_eval_term(x['arg'], krow_g, sc_hyps, as_bytes=True)  # type: ignore[misc]
                    return f'(evalBOkOrOv_rtSlice {_ov_b(x["arg"], sc_hyps)} {cap_s} {_ov_i(x["offset"], sc_hyps)} {_ov_i(x["count"], sc_hyps)} {_err_i(x["offset"])} {_err_i(x["count"])})'
                if k == 'pack8':
                    return f'(evalBOkOrOv_pack8 {_ov_i(x["arg"], sc_hyps)})'
                if k == 'pack16':
                    return f'(evalBOkOrOv_pack16 {_ov_i(x["arg"], sc_hyps)})'
                if k == 'pack32':
                    return f'(evalBOkOrOv_pack32 {_ov_i(x["arg"], sc_hyps)})'
                if k == 'rt_concat':
                    bl = 'evalBListOkOrOv_nil'
                    rest_nodes: list[Any] = []
                    for pt in reversed(x['parts']):
                        t = 'evalExtBList_nil_err'
                        for rn in rest_nodes:
                            t = f'(evalExtBList_cons_err {_emit_guard_err_ex_term_b(rn, krow_g=krow_g)} {t})'
                        bl = f'(evalBListOkOrOv_cons {_ov_b(pt, sc_hyps)} {bl} (fun _err hne => {t}))'
                        rest_nodes.insert(0, pt)
                    return f'(evalBOkOrOv_concatv {bl} (by dsimp only [cModule_{tag}]; simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons, List.length_nil, List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, byteSlice, List.length_take, List.length_drop, valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]; omega))'
                raise ValueError(f'Unsupported ok_or_ov bytes expr: {x}')
            def _ov_i(x: dict[str, Any], sc_hyps: list[str]) -> str:
                if not _guard_may_overflow(x, helpers_m):
                    # Reuse single-expr ok term via tiny wrapper
                    return f'(evalIOkOrOv_of_ok {_emit_guard_eval_term(x, krow_g, sc_hyps, True)})'
                k = x['kind']
                if k == 'rt_arith' and x['op'] == 'add':
                    return f'(evalIOkOrOv_rtAdd {_ov_i(x["lhs"], sc_hyps)} {_ov_i(x["rhs"], sc_hyps)} {_err_i(x["rhs"])})'
                if k == 'rt_arith' and x['op'] == 'sub':
                    return f'(evalIOkOrOv_rtSub {_ov_i(x["lhs"], sc_hyps)} {_ov_i(x["rhs"], sc_hyps)} {_err_i(x["rhs"])})'
                if k == 'rt_arith' and x['op'] == 'mul':
                    return f'(evalIOkOrOv_rtMul {_ov_i(x["lhs"], sc_hyps)} {_ov_i(x["rhs"], sc_hyps)} {_err_i(x["rhs"])})'
                if k == 'ite':
                    h1 = _fsc(); h2 = _fsc()
                    return f'(evalIOkOrOv_ite_sc {_ov_p(x["cond"], sc_hyps)} (fun {h1} => {_ov_i(x["then"], sc_hyps + [h1])}) (fun {h2} => {_ov_i(x["else"], sc_hyps + [h2])}) {_err_i(x["then"])} {_err_i(x["else"])})'
                if k == 'min':
                    return f'(evalIOkOrOv_min {_ov_i(x["lhs"], sc_hyps)} {_ov_i(x["rhs"], sc_hyps)} {_err_i(x["rhs"])})'
                if k == 'binop' and x['op'] == 'mul':
                    def _ov_ub(nd: dict[str, Any]) -> int:
                        nk = nd.get('kind', '')
                        if nk == 'int': return int(nd['value'])
                        if nk in ('fsa_rt_at', 'rt_at'): return 255
                        if nk == 'trunc_u': return int(nd['modulus']) - 1
                        if nk == 'binop' and nd.get('op') == 'shr' and nd['rhs'].get('kind') == 'int':
                            return _ov_ub(nd['lhs']) >> int(nd['rhs']['value'])
                        if nk == 'binop' and nd.get('op') == 'mul':
                            return _ov_ub(nd['lhs']) * _ov_ub(nd['rhs'])
                        if nk == 'helper_call': return _ov_ub(helpers_m[nd['callee']]['expr'])
                        raise ValueError(f'No static nonneg ub for ok_or_ov mul operand: {nd}')
                    def _ov_bd_pf(nd: dict[str, Any], ub: int) -> str:
                        nk = nd.get('kind', '')
                        if nk == 'int': return f'(by decide : 0 ≤ {int(nd["value"])} ∧ {int(nd["value"])} ≤ {ub})'
                        if nk in ('fsa_rt_at', 'rt_at'): return '(by have := fsa_byteAt_range _ _; omega)'
                        if nk == 'trunc_u': return f'(by have := fsaTruncU_range {int(nd["modulus"])} _ (by decide); omega)'
                        if nk == 'binop' and nd.get('op') == 'shr' and nd['rhs'].get('kind') == 'int':
                            return '(by unfold fsaShr; simp only [Nat.shiftRight_eq_div_pow]; have := fsaTruncU_range 65536 _ (by decide); omega)'
                        if nk == 'helper_call': return _ov_bd_pf(helpers_m[nd['callee']]['expr'], ub)
                        raise ValueError(f'No ok_bd for {nd}')
                    def _ov_only_bd_pf(nd: dict[str, Any], ub: int) -> str:
                        nk = nd.get('kind', '')
                        if nk == 'int':
                            return '(fun _ hv => by unfold evalExtI at hv; simp at hv)'
                        if nk in ('fsa_rt_at', 'rt_at'):
                            return '(fun _ hv => evalExtI_rtAt_ov_bd hv)'
                        if nk == 'trunc_u':
                            return '(fun _ hv => evalExtI_truncU_ov_bd (by decide) hv)'
                        if nk == 'binop' and nd.get('op') == 'shr' and nd['rhs'].get('kind') == 'int':
                            return f'(fun _ hv => by have ht := evalExtI_shrE_ov_bd {_ov_only_bd_pf(nd["lhs"], _ov_ub(nd["lhs"]))} hv; omega)'
                        if nk == 'helper_call':
                            return _ov_only_bd_pf(helpers_m[nd['callee']]['expr'], ub)
                        raise ValueError(f'No ov_bd for {nd}')
                    def _ov_err_bd_pf(nd: dict[str, Any], ub: int) -> str:
                        nk = nd.get('kind', '')
                        if nk == 'int':
                            return f'(fun _ _ => by refine ⟨{int(nd["value"])}, by unfold evalExtI; rfl, by decide, by decide⟩)'
                        if nk in ('fsa_rt_at', 'rt_at'):
                            return f'(fun _err hne => evalExtI_rtAt_err_bd hne {_emit_guard_err_ex_term(nd["arg"], krow_g=krow_g, as_bytes=True)} {_emit_guard_err_ex_term(nd["offset"], krow_g=krow_g)})'
                        if nk == 'helper_call': return _ov_err_bd_pf(helpers_m[nd['callee']]['expr'], ub)
                        raise ValueError(f'No err_bd proof for ok_or_ov mul operand: {nd}')
                    lhi_ = _ov_ub(x['lhs']); rhi_ = _ov_ub(x['rhs'])
                    return (
                        f'(evalIOkOrOv_mulE_bd (lhi := {lhi_}) (rhi := {rhi_}) '
                        f'{_ov_i(x["lhs"], sc_hyps)} {_ov_i(x["rhs"], sc_hyps)} '
                        f'{_ov_bd_pf(x["lhs"], lhi_)} {_ov_bd_pf(x["rhs"], rhi_)} '
                        f'(by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) '
                        f'{_ov_only_bd_pf(x["lhs"], lhi_)} '
                        f'{_ov_only_bd_pf(x["rhs"], rhi_)} '
                        f'{_ov_err_bd_pf(x["rhs"], rhi_)})'
                    )
                if k == 'binop' and x['op'] == 'shr' and x['rhs'].get('kind') == 'int':
                    return f'(evalIOkOrOv_shrE (sh := {int(x["rhs"]["value"])}) {_ov_i(x["lhs"], sc_hyps)})'
                if k == 'trunc_u':
                    return f'(evalIOkOrOv_truncU (mod := {int(x["modulus"])}) {_ov_i(x["arg"], sc_hyps)})'
                if k in ('fsa_rt_at', 'rt_at'):
                    cap_s = f'(by dsimp only [cModule_{tag}]; simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons, List.length_nil, byteSlice, List.length_take, List.length_drop, valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]; omega)'
                    if not _guard_may_overflow(x['arg'], helpers_m):
                        _, cap_s = _emit_guard_eval_term(x['arg'], krow_g, sc_hyps, as_bytes=True)  # type: ignore[misc]
                    return f'(evalIOkOrOv_rtAt {_ov_b(x["arg"], sc_hyps)} {cap_s} {_ov_i(x["offset"], sc_hyps)} {_err_i(x["offset"])})'
                if k == 'bytes_len':
                    return f'(evalIOkOrOv_bytesLen {_ov_b(x["arg"], sc_hyps)})'
                if k == 'rt_csum':
                    def _ov_bl(parts: list[Any], sc_h: list[str]) -> str:
                        bl = 'evalBListOkOrOv_nil'
                        rest_nodes: list[Any] = []
                        for pt in reversed(parts):
                            def _err_bl(rns: list[Any]) -> str:
                                t = 'evalExtBList_nil_err'
                                for rn in reversed(rns):
                                    t = f'(evalExtBList_cons_err {_emit_guard_err_ex_term_b(rn, krow_g=krow_g)} {t})'
                                return f'(fun _err hne => {t})'
                            bl = f'(evalBListOkOrOv_cons {_ov_b(pt, sc_h)} {bl} {_err_bl(list(rest_nodes))})'
                            rest_nodes.insert(0, pt)
                        return bl
                    return f'(evalIOkOrOv_rtCsumv {_ov_bl(x["parts"], sc_hyps)} (by dsimp only [cModule_{tag}]; simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons, List.length_nil, List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, byteSlice, List.length_take, List.length_drop, valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, fsaPack8_len, fsaPack16_len, fsaPack32_len, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]; omega))'
                if k in ('fsa_rt_u16be', 'rt_u16be'):
                    bx = x['arg']
                    while bx.get('kind') == 'helper_call':
                        bx = helpers_m[bx['callee']]['expr']
                    if bx.get('kind') == 'rt_slice' and not _guard_may_overflow(bx['arg'], helpers_m) and not _guard_may_overflow(x['offset'], helpers_m):
                        bt_s, cap_s = _emit_guard_eval_term(bx['arg'], krow_g, sc_hyps, as_bytes=True)  # type: ignore[misc]
                        rd_s = _emit_guard_eval_term(x['offset'], krow_g, sc_hyps, as_int=True)
                        return f'(evalIOkOrOv_rtU16be_rtSlice {bt_s} {cap_s} {_ov_i(bx["offset"], sc_hyps)} {_ov_i(bx["count"], sc_hyps)} {rd_s} (by unfold inI64 Int64Min Int64Max; decide) {_err_i(bx["count"])} {_err_i(x["offset"])})'
                if k == 'helper_call':
                    h = helpers_m[x['callee']]
                    inner = _ov_i(h['expr'], sc_hyps)
                    return inner
                raise ValueError(f'Unsupported ok_or_ov int expr: {x}')
            def _ov_p(x: dict[str, Any], sc_hyps: list[str]) -> str:
                if not _guard_may_overflow(x, helpers_m):
                    return f'(evalPOkOrOv_of_ok {_emit_guard_eval_term(x, krow_g=krow_g, sc_init=sc_hyps)})'
                k = x['kind']
                if k == 'unary' and x['op'] == 'not':
                    return f'(evalPOkOrOv_not {_ov_p(x["arg"], sc_hyps)})'
                if k == 'binop':
                    op = x['op']
                    if op == 'and':
                        hn = _fsc()
                        return f'(evalPOkOrOv_and_sc {_ov_p(x["lhs"], sc_hyps)} (fun {hn} => {_ov_p(x["rhs"], sc_hyps + [hn])}) {_err_i(x["rhs"])})'
                    if op == 'or':
                        hn = _fsc()
                        return f'(evalPOkOrOv_or_sc {_ov_p(x["lhs"], sc_hyps)} (fun {hn} => {_ov_p(x["rhs"], sc_hyps + [hn])}) {_err_i(x["rhs"])})'
                    if op in ('ge', 'le', 'eq', 'ne', 'lt', 'gt'):
                        return f'(evalPOkOrOv_{op} {_ov_i(x["lhs"], sc_hyps)} {_ov_i(x["rhs"], sc_hyps)} {_err_i(x["rhs"])})'
                if k == 'helper_call':
                    h = helpers_m[x['callee']]
                    inner = _ov_p(h['expr'], sc_hyps)
                    if h['memo_slot'] is not None:
                        return f'(evalPOkOrOv_memo {h["memo_slot"]} {inner})'
                    return inner
                raise ValueError(f'Unsupported ok_or_ov bool expr: {x}')
            return _ov_p(e, [])

        def _emit_guard_eval_term_i(e: dict[str, Any], krow_g: list[int] | None, sc_hyps: list[str]) -> str:
            helpers_m = pb_m['expr_helpers']
            byte_lits_m = pb_m['byte_literals']
            def _cap_pf(bx: dict[str, Any]) -> str:
                k = bx['kind']
                if k == 'bvar':
                    return f'(by dsimp only [cModule_{tag}]; have := hbv_{bx["slot"]}.2; omega)'
                if k == 'ev_bytes':
                    return f'(by dsimp only [cModule_{tag}]; simp only [argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]; have := hargs; omega)'
                if k == 'rt_slice':
                    return _cap_pf(bx['arg'])
                if k == 'helper_call':
                    return _cap_pf(helpers_m[bx['callee']]['expr'])
                return f'(by dsimp only [cModule_{tag}]; simp; omega)'
            def _b(bx: dict[str, Any]) -> str:
                k = bx['kind']
                if k == 'bytes_empty': return '(evalExtB_lit_eq ([] : Bytes))'
                if k == 'lit_bytes': return f'(evalExtB_lit_eq {_lbytes(byte_lits_m[bx["name"]][:bx["len"]])})'
                if k == 'bvar': return f'(evalExtB_bvar_eq {bx["slot"]})'
                if k == 'ev_bytes': return f'(evalExtB_evBytes_eq {bx["slot"]})'
                if k == 'rt_slice': return f'(evalExtB_rtSlice_eq {_b(bx["arg"])} {_i(bx["offset"])} {_i(bx["count"])} {_cap_pf(bx["arg"])})'
                if k == 'helper_call': return _b(helpers_m[bx['callee']]['expr'])
                raise ValueError(f'Unsupported guard byte expr in _i: {bx}')
            def _i(ix: dict[str, Any]) -> str:
                k = ix['kind']
                if k == 'int': return f'(evalExtI_lit_eq {_lint(ix["value"])})'
                if k == 'state_var': return f'(evalExtI_svar_eq {ix["slot"]})'
                if k == 'ev_i64': return f'(evalExtI_evInt_eq {ix["slot"]})'
                if k == 'bytes_len': return f'(evalExtI_bytesLen_eq {_b(ix["arg"])})'
                if k == 'helper_call':
                    h = helpers_m[ix['callee']]
                    inner = _i(h['expr'])
                    if h['memo_slot'] is not None:
                        return f'(evalExtI_memo_int {h["memo_slot"]} {inner})'
                    return inner
                raise ValueError(f'Unsupported guard int expr in _i: {ix}')
            return _i(e)

        if _use_fast_inv:
            _fast_inv_lines = list(_inv_block_lines[:-1])
            _fast_inv_lines.append(f'  dsimp only [cModule_{tag}]')
            for _inv_e in pb_m['check_inv_err']:
                _inv_term = _emit_guard_eval_term(_inv_e, krow_g=None)
                _fast_inv_lines.append(
                    f'  refine evalExtInvs_cons_true {_inv_term} '
                    f'(by simp only [Value, {all_rws_i}, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, Bool.not_eq_false\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast]; (try repeat\' (apply And.intro)); all_goals (first | omega | grind)) ?_'
                )
            _fast_inv_lines.append('  rfl')
            _fast_inv_lines.append('')
            lines.extend(_fast_inv_lines)

        rule_gidx_g = tb_m['rule_gidx']
        for gi in range(n_guards):
            ri = gidx_to_rule[gi]
            ei = event_names.index(rules[ri]['event'])
            is_tmr = any(event_names.index(rules[rk]['event']) in timer_event_to_ti for rk in range(len(rules)) if rule_gidx_g[rk] == gi)
            args_ty = '[]' if is_tmr else 'args'
            env_expr = 'env' if is_tmr else '(argsToEnv args)'
            fields_expr = 'fields'
            if gi in guard_ov_set:
                lines.extend([
                    f'private theorem guard_{gi}_ok_or_ov_{tag} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
                ] + ([f'    (env : CExtEnv) (fields : TypedIR.Values)'] if is_tmr else [f'    (args : List CExtVal) (fields : TypedIR.Values)']) + [
                    f'    (hrel : ExtTimedStateRelM c s)' + ('' if is_tmr else f' (hargs : argsMatchesIR {ei} args fields)') + ' :',
                    f'    evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_expr} FSA_OK {gi} =',
                    f'    some (TypedMachine.eval {{ s with now := nowMs }} {fields_expr} Approved.rule_{ri}.guard, FSA_OK) ∨',
                    f'    ∃ b\', evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_expr} FSA_OK {gi} = some (b\', FSA_ERR_OVERFLOW) := by',
                ])
                lines.extend(sv_unpack.splitlines())
                lines.extend(bv_unpack.splitlines())
                if not is_tmr:
                    krow = ev_kinds[ei]
                    lines.extend(_unpack_args_lines('  ', krow, prefix='v', bprefix='b'))
                    ind = '  ' + '    ' * len(krow) + ('  ' if krow else '')
                    g_args_lit = '[' + ', '.join(
                        (f'CExtVal.int v{fi}' if k in (0, 1, 2) else f'CExtVal.bytes b{fi}')
                        for fi, k in enumerate(krow)
                    ) + ']'
                    g_env = f'(argsToEnv {g_args_lit})'
                else:
                    ind = '  '
                    g_env = 'env'
                g_ov_term = _emit_guard_ok_or_ov_term(pb_m['eval_guard']['guards'][gi], krow_g=None if is_tmr else ev_kinds[ei])
                g_ir_simp = _scoped_ir_simp([f'rule_{ri}'])
                lines.extend([
                    f'{ind}try (simp only [argsMatchesIR] at hargs)',
                    f'{ind}have hgb := evalExtGuard_ok_or_ov_of_bool cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {g_env} {gi} _ _ rfl {g_ov_term}',
                    f'{ind}rcases hgb with hok | ⟨b\', hov⟩',
                    f'{ind}· left; rw [hok]; apply congrArg (fun x => some (x, FSA_OK))',
                    f'{ind}  apply Bool.eq_iff_iff.mpr',
                    f'{ind}  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false\', Bool.not_eq_false, Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]',
                    f'{ind}  simp only [argsToEnv, emptyEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, List.replicate, TypedMachine.eval, TypedMachine.context, Approved.rule_{ri}, {g_ir_simp}eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge, TypedIR.getValue, equalValue_int_eq, equalValue_oct_eq{val_eq_suffix}]',
                    f'{ind}  simp only [TypedIR.eval, TypedIR.getValue, equalValue_int_eq, equalValue_oct_eq{val_eq_suffix}]',
                    f'{ind}  try simp only [hargs]',
                    f'{ind}  try simp only [ge_iff_le, int_beq_eq_decide]',
                    f'{ind}  try (exact Iff.rfl)',
                    f'{ind}  all_goals (try simp only [Int.reduceAdd, Int.reduceLE, Int.reduceLT, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false\', Bool.not_eq_false, Bool.not_eq_true, Int.ofNat_eq_natCast, ge_iff_le, and_assoc, int_beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not, byteAt_pack8_0, byteAt_pack16_0, byteAt_pack16_1, byteAt_pack32_0, byteAt_pack32_1, byteAt_pack32_2, byteAt_pack32_3])',
                    f'{ind}  all_goals (repeat (first | rw [byteAt_mul16_div256_mod256 _ (fsa_byteAt_range _ _).1 (fsa_byteAt_range _ _).2] | rw [fsaBitAndU64_7_bitAnd32_255_trunc_eq _] | rw [fsaBitAndU64_7_eq_mod8 _ (fsa_byteAt_range _ _).1] | rw [fsaMod8_cascade_le_eq_mod _ (fsa_byteAt_range _ _).1 (fsa_byteAt_range _ _).2] | rw [fsaMod8_cascade_le_eq_mod _ (emod_256_bounds _).1 (emod_256_bounds _).2] | rw [emod_256_emod_8] | rw [fsaSub_mod8_u16_eq _ (by simp only [byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast, int_toNat_lit, Int.reduceToNat]; omega) (by simp only [byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast, int_toNat_lit, Int.reduceToNat]; omega)] | rw [fsaDiv16_u16_eq _ (fsa_byteAt_range _ _).1 (fsa_byteAt_range _ _).2] | rw [fsaTruncU8_mul64_eq _ (fsa_byteAt_range _ _).1]))',
                    f'{ind}  all_goals (try simp only [Int.reduceLE, Int.reduceLT, Int.ofNat_eq_natCast, ge_iff_le, int_beq_eq_decide, decide_eq_true_eq, decide_eq_true_iff, decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false\', byteAt_pack8_0, byteAt_pack16_0, byteAt_pack16_1, byteAt_pack32_0, byteAt_pack32_1, byteAt_pack32_2, byteAt_pack32_3])',
                    f'{ind}  all_goals (first | rfl | exact Iff.rfl | (simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false\', decide_eq_true_iff, decide_eq_false_iff_not, beq_iff_eq, int_beq_eq_decide]; first | rfl | exact Iff.rfl) | grind)',
                    f'{ind}· right; exact ⟨b\', hov⟩',
                    '',
                ])
            else:
                lines.extend([
                    f'private theorem guard_{gi}_eq_ir_{tag} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
                ] + ([f'    (env : CExtEnv) (fields : TypedIR.Values)'] if is_tmr else [f'    (args : List CExtVal) (fields : TypedIR.Values)']) + [
                    f'    (hrel : ExtTimedStateRelM c s)' + ('' if is_tmr else f' (hargs : argsMatchesIR {ei} args fields)') + ' :',
                    f'    evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_expr} FSA_OK {gi} =',
                    f'    some (TypedMachine.eval {{ s with now := nowMs }} {fields_expr} Approved.rule_{ri}.guard, FSA_OK) := by',
                ])
                lines.extend(sv_unpack.splitlines())
                lines.extend(bv_unpack.splitlines())
                if not is_tmr:
                    krow = ev_kinds[ei]
                    lines.extend(_unpack_args_lines('  ', krow, prefix='v', bprefix='b'))
                    ind = '  ' + '    ' * len(krow) + ('  ' if krow else '')
                    if krow:
                        g_args_lit = '[' + ', '.join(
                            (f'CExtVal.int v{fi}' if k in (0, 1, 2) else f'CExtVal.bytes b{fi}')
                            for fi, k in enumerate(krow)
                        ) + ']'
                        g_env = f'(argsToEnv {g_args_lit})'
                    else:
                        g_env = '(argsToEnv [])'
                else:
                    ind = '  '
                    g_env = 'env'
                g_term = _emit_guard_eval_term(pb_m['eval_guard']['guards'][gi], krow_g=None if is_tmr else ev_kinds[ei])
                g_ir_simp = _scoped_ir_simp([f'rule_{ri}'])
                lines.extend([
                    f'{ind}try (simp only [argsMatchesIR] at hargs)',
                    f'{ind}have hgb := evalExtGuard_of_bool cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {g_env} {gi} _ _ rfl {g_term}',
                    f'{ind}rw [hgb]; clear hgb',
                    f'{ind}apply congrArg (fun x => some (x, FSA_OK))',
                    f'{ind}apply Bool.eq_iff_iff.mpr',
                    f'{ind}try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false\', Bool.not_eq_false, Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]',
                    f'{ind}simp only [argsToEnv, emptyEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, List.replicate, TypedMachine.eval, TypedMachine.context, Approved.rule_{ri}, {g_ir_simp}eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge, TypedIR.getValue, equalValue_int_eq, equalValue_oct_eq{val_eq_suffix}]',
                    f'{ind}simp only [TypedIR.eval, TypedIR.getValue, equalValue_int_eq, equalValue_oct_eq{val_eq_suffix}]',
                    f'{ind}try simp only [hargs]',
                    f'{ind}try simp only [ge_iff_le, int_beq_eq_decide]',
                    f'{ind}try (exact Iff.rfl)',
                    f'{ind}all_goals (try simp only [Int.reduceAdd, Int.reduceLE, Int.reduceLT, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false\', Bool.not_eq_false, Bool.not_eq_true, Int.ofNat_eq_natCast, ge_iff_le, and_assoc, int_beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not, byteAt_pack8_0, byteAt_pack16_0, byteAt_pack16_1, byteAt_pack32_0, byteAt_pack32_1, byteAt_pack32_2, byteAt_pack32_3])',
                    f'{ind}all_goals (repeat (first | rw [byteAt_mul16_div256_mod256 _ (fsa_byteAt_range _ _).1 (fsa_byteAt_range _ _).2] | rw [fsaBitAndU64_7_bitAnd32_255_trunc_eq _] | rw [fsaBitAndU64_7_eq_mod8 _ (fsa_byteAt_range _ _).1] | rw [fsaMod8_cascade_le_eq_mod _ (fsa_byteAt_range _ _).1 (fsa_byteAt_range _ _).2] | rw [fsaMod8_cascade_le_eq_mod _ (emod_256_bounds _).1 (emod_256_bounds _).2] | rw [emod_256_emod_8] | rw [fsaSub_mod8_u16_eq _ (by simp only [byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast, int_toNat_lit, Int.reduceToNat]; omega) (by simp only [byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast, int_toNat_lit, Int.reduceToNat]; omega)] | rw [fsaDiv16_u16_eq _ (fsa_byteAt_range _ _).1 (fsa_byteAt_range _ _).2] | rw [fsaTruncU8_mul64_eq _ (fsa_byteAt_range _ _).1]))',
                    f'{ind}all_goals (try simp only [Int.reduceLE, Int.reduceLT, Int.ofNat_eq_natCast, ge_iff_le, int_beq_eq_decide, decide_eq_true_eq, decide_eq_true_iff, decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false\', byteAt_pack8_0, byteAt_pack16_0, byteAt_pack16_1, byteAt_pack32_0, byteAt_pack32_1, byteAt_pack32_2, byteAt_pack32_3])',
                    f'{ind}all_goals (first | rfl | exact Iff.rfl | (simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false\', decide_eq_true_iff, decide_eq_false_iff_not, beq_iff_eq, int_beq_eq_decide]; first | rfl | exact Iff.rfl) | grind)',
                ])
                lines.append('')
            if gi in risky_bucket_guards:
                lines.extend([
                    f'private theorem guard_{gi}_err_ex_{tag} (c : CExtMachine) (nowMs : Int) (env : CExtEnv) (err : Int) (hne : err ≠ FSA_OK) :',
                    f'    ∃ b, evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} env err {gi} = some (b, err) :=',
                    f'  evalExtGuard_err_of_i {gi} _ rfl {_emit_guard_err_ex_term(pb_m["eval_guard"]["guards"][gi], krow_g=None if is_tmr else ev_kinds[ei])}',
                    '',
                ])

        # Helper to render a scalar cert operand over `c`
            def _render_ext_cert_op(e: dict[str, Any]) -> str:
                k = e['kind']
                if k == 'int':
                    return _lint(e['value'])
                if k == 'state_var':
                    return f'(c.svars {e["slot"]})'
                if k == 'unary' and e['op'] == 'neg':
                    return f'(-({_render_ext_cert_op(e["arg"])}))'
                if k == 'ite':
                    def _rc_b(be: dict[str, Any]) -> str:
                        bk = be['kind']
                        if bk == 'binop' and be['op'] in ('eq', 'ne', 'lt', 'le', 'gt', 'ge'):
                            os_ = {'eq': '=', 'ne': '≠', 'lt': '<', 'le': '≤', 'gt': '>', 'ge': '≥'}[be['op']]
                            return f'(({_render_ext_cert_op(be["lhs"])}) {os_} ({_render_ext_cert_op(be["rhs"])}))'
                        if bk == 'binop' and be['op'] == 'and':
                            return f'(({_rc_b(be["lhs"])}) ∧ ({_rc_b(be["rhs"])}))'
                        if bk == 'binop' and be['op'] == 'or':
                            return f'(({_rc_b(be["lhs"])}) ∨ ({_rc_b(be["rhs"])}))'
                        if bk == 'unary' and be['op'] == 'not':
                            return f'(¬({_rc_b(be["arg"])}))'
                        return f'(({_render_ext_cert_op(be)}) ≠ 0)'
                    return f'(if {_rc_b(e["cond"])} then ({_render_ext_cert_op(e["then"])}) else ({_render_ext_cert_op(e["else"])}))'
                if k == 'trunc_u':
                    return f'(fsaTruncU {int(e["modulus"])} ({_render_ext_cert_op(e["arg"])}))'
                if k == 'bit_and':
                    fn = 'fsaBitAndU32' if int(e.get('width', 64)) == 32 else 'fsaBitAndU64'
                    return f'({fn} ({_render_ext_cert_op(e["lhs"])}) ({_render_ext_cert_op(e["rhs"])}))'
                if k == 'binop' and e['op'] == 'shr' and e['rhs'].get('kind') == 'int':
                    return f'(fsaShr ({_render_ext_cert_op(e["lhs"])}) {int(e["rhs"]["value"])})'
                if k in ('binop', 'rt_arith'):
                    op_sym = {'add': '+', 'sub': '-', 'mul': '*'}.get(e['op'])
                    if op_sym is None:
                        raise ValueError(f'Unsupported cert op in ext_timed: {e}')
                    return f'(({_render_ext_cert_op(e["lhs"])}) {op_sym} ({_render_ext_cert_op(e["rhs"])}))'
                raise ValueError(f'Unsupported cert operand in ext_timed: {e}')

        # Per-rule / per-invariant cert-site safety theorems (fast mode only, once per cert site)
        if tag == 'fast':
            for ci_idx, cs in enumerate(cert_site_records):
                aidx = cs['aidx']
                ri_match = next((ri for ri, a in enumerate(tb_m['rule_aidx']) if a == aidx), None)
                op_sym = {'add': '+', 'sub': '-', 'mul': '*'}.get(cs['op'])
                if op_sym is None:
                    raise ValueError(f'Unsupported cert op: {cs["op"]}')
                fast_fn = {'add': 'fsaAddCertFast', 'sub': 'fsaSubCertFast', 'mul': 'fsaMulCertFast'}[cs['op']]
                strict_fn = {'add': 'fsaAdd', 'sub': 'fsaSub', 'mul': 'fsaMul'}[cs['op']]
                eq_thm = {'add': 'fsaAddCertFast_eq_fsaAdd', 'sub': 'fsaSubCertFast_eq_fsaSub', 'mul': 'fsaMulCertFast_eq_fsaMul'}[cs['op']]
                lhs_s = _render_ext_cert_op(cs['lhs'])
                rhs_s = _render_ext_cert_op(cs['rhs'])
                t_cert = f'cert_site_{ci_idx}_safe'
                lines.extend([
                    f'theorem {t_cert} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
                    f'    (hrel : ExtTimedStateRelM c s)',
                    f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)'
                    + (f'\n    (hg : TypedMachine.eval {{ s with now := nowMs }} zeroValues Approved.rule_{ri_match}.guard = true)' if ri_match is not None else '') + ' :',
                    f'    inI64 {lhs_s} ∧',
                    f'    inI64 {rhs_s} ∧',
                    f'    inI64 ({lhs_s} {op_sym} {rhs_s}) ∧',
                    f'    {fast_fn} {lhs_s} {rhs_s} FSA_OK =',
                    f'    some ({strict_fn} {lhs_s} {rhs_s} FSA_OK) := by',
                ])
                lines.extend(sv_unpack.splitlines())
                lines.extend([
                    f'  have hinv := hadm.valid',
                    f'  simp only [invariantsHold, Approved.model, {inv_ir_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context, eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge] at hinv',
                    f'  simp only [TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq] at hinv',
                    f'  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, int_beq_eq_decide, decide_eq_true_any, decide_eq_false_any, decide_eq_true_eq, decide_eq_false_iff_not] at hinv',
                ])
                if ri_match is not None:
                    c_ir_simp = _scoped_ir_simp([f'rule_{ri_match}'])
                    lines.append(
                        f'  simp only [Approved.rule_{ri_match}, {c_ir_simp}TypedMachine.eval, TypedMachine.context, eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge, Bool.and_eq_true, Bool.and_true] at hg'
                    )
                    lines.append(
                        f'  simp only [TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq] at hg'
                    )
                    lines.append(
                        f'  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, int_beq_eq_decide, decide_eq_true_any, decide_eq_false_any, decide_eq_true_eq, decide_eq_false_iff_not] at hg'
                    )
                _hsv_rw = ', '.join(f'hsv_{ci}.1' for ci in range(num_svars))
                lines.extend([
                    f'  have hbd : inI64 {lhs_s} ∧ inI64 {rhs_s} ∧ inI64 ({lhs_s} {op_sym} {rhs_s}) := by',
                    f'    unfold inI64 Int64Min Int64Max at *',
                    f'    try (simp only [Value, Bool.and_eq_true, decide_eq_true_any, decide_eq_true_eq, ge_iff_le, and_assoc] at hinv)',
                    f'    try (revert hinv; simp only [Value, and_assoc, and_imp]; intros)',
                    *([f'    try simp only [Value, {_hsv_rw}] at *'] if _hsv_rw else []),
                    f'    try dsimp only [Value, TypedIR.Value] at *',
                    f'    repeat\' (apply And.intro)',
                    f'    all_goals (first | decide | omega)',
                    f'  exact ⟨hbd.1, hbd.2.1, hbd.2.2, by rw [({eq_thm} _ _ hbd.1 hbd.2.1 hbd.2.2).1, ({eq_thm} _ _ hbd.1 hbd.2.1 hbd.2.2).2]⟩',
                    '',
                ])
                _add_thm(t_cert)

        # Collect all positive constant arm_timer delays dynamically across the module
        all_pos_delays: list[int] = []
        for st_list in pb_m['run_action']['actions'].values():
            for s_ast in st_list:
                if s_ast['kind'] == 'arm_timer' and s_ast['delay']['kind'] == 'int':
                    dv = int(s_ast['delay']['value'])
                    if dv > 0 and dv not in all_pos_delays:
                        all_pos_delays.append(dv)
        pos_delay_rws = ', '.join(
            f'show ¬ ({_lint(dv)} ≤ 0) by omega' for dv in sorted(all_pos_delays)
        )
        pos_delay_suffix = f', {pos_delay_rws}' if pos_delay_rws else ''

        # Index cert sites by action index for generic cert rewriting
        cert_by_aidx: dict[int, list[dict[str, Any]]] = {}
        for cs in cert_site_records:
            cert_by_aidx.setdefault(cs['aidx'], []).append(cs)

        byte_slice_len_rws = ', '.join(f'byteSlice_len_le_{cap}' for cap in sorted(set(bvar_caps)))
        # Per-rule refinement lemmas `rule_{ri}_refines_{tag}`
        for ri, rdef in enumerate(rules):
            si = state_names.index(rdef['from'])
            to_st = state_names.index(rdef['to'])
            ei = event_names.index(rdef['event'])
            aidx = tb_m['rule_aidx'][ri]
            is_tmr = ei in timer_event_to_ti
            firing_ti = timer_event_to_ti[ei] if is_tmr else None
            firing_ir = c_to_ir_timer[firing_ti] if is_tmr else None
            firing_lean = f'(some {firing_ir})' if is_tmr else 'none'
            env_expr = 'emptyEnv' if is_tmr else '(argsToEnv args)'
            fields_expr = 'zeroValues' if is_tmr else 'fields'
            c_base = f'(setExtActive {{ c with nowMs := nowMs }} {firing_ti} false)' if is_tmr else '{ c with nowMs := nowMs }'
            s_base = f'(cancelTimer {{ s with now := nowMs }} {firing_ir})' if is_tmr else '{ s with now := nowMs }'
            acts_ast = pb_m['run_action']['actions'][aidx]
            has_cap, has_arm, has_cert = _action_risks(acts_ast, pb_m)
            has_bc_r = any(s['kind'] in ('if_append_bvar', 'append_bvar') for s in acts_ast)
            t_rule = f'rule_{ri}_refines_{tag}'
            _rule_insert_pos = len(lines)

            # Collect exact constant delays in `armTimer` stmts
            arm_delays = []
            for s_ast in acts_ast:
                if s_ast['kind'] == 'arm_timer' and s_ast['delay']['kind'] == 'int':
                    d = int(s_ast['delay']['value'])
                    if d not in arm_delays:
                        arm_delays.append(d)

            post_disj = [
                f'(∃ c\' emits t, evalExtRunAction cfg_{tag} cModule_{tag} {c_base} {env_expr} FSA_OK {aidx} {to_st} = some (true, c\', emits, FSA_OK) ∧\n'
                f'      runRule Approved.model {{ s with now := nowMs }} Approved.rule_{ri} {fields_expr} {ei} {firing_lean} = .ok t ∧\n'
                f'      ExtTimedStateRelM c\' t.after ∧ emitsMatchIR emits t.emitted ∧ t.after.now = nowMs)',
            ]
            if has_arm:
                post_disj.append(
                    f'(∃ c\', evalExtRunAction cfg_{tag} cModule_{tag} {c_base} {env_expr} FSA_OK {aidx} {to_st} = some (false, c\', [], FSA_ERR_OVERFLOW))'
                )
            if has_bc_r:
                post_disj.append(
                    f'(∃ c\', evalExtRunAction cfg_{tag} cModule_{tag} {c_base} {env_expr} FSA_OK {aidx} {to_st} = some (false, c\', [], FSA_ERR_BYTE_CAP))'
                )

            sig = [
                f'theorem {t_rule} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
            ]
            if not is_tmr:
                sig.append(f'    (args : List CExtVal) (fields : TypedIR.Values)')
            sig.extend([
                f'    (hrel : ExtTimedStateRelM c s)',
                f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
                f'    (hst : s.state = {si})',
                f'    (hni64 : inI64 nowMs)',
            ])
            if not is_tmr:
                sig.append(f'    (hargs : argsMatchesIR {ei} args fields)')
            sig.extend([
                f'    (hg : TypedMachine.eval {{ s with now := nowMs }} {fields_expr} Approved.rule_{ri}.guard = true) :',
                '    ' + ' ∨\n    '.join(post_disj) + ' := by',
            ])
            lines.extend(sig)

            lines.extend(sv_unpack.splitlines())
            lines.extend(bv_unpack.splitlines())
            for ci, gi in enumerate(svar_ir_slots):
                if var_types[gi] == 'int':
                    lines.append(f'  have hsv_i64_{ci} : inI64 (s.values.integers {gi}) := hsv_{ci}.1 ▸ hsv_{ci}.2')
            for ci, gi in enumerate(bvar_ir_slots):
                lines.append(f'  have hbv_len_{ci} : (s.values.buffers {gi}).length ≤ {bvar_caps[ci]} := hbv_{ci}.1 ▸ hbv_{ci}.2')
            r_ir_simp = _scoped_ir_simp([f'rule_{ri}'])
            ri_inv_simp = _scoped_ir_simp([f'rule_{ri}'], include_invs=True)
            if hinv_extract_ok:
                lines.extend([
                    f'  have hinv := hinv_to_facts s hadm.valid',
                    f'  simp only [Approved.rule_{ri}, {r_ir_simp}TypedMachine.eval, TypedMachine.context, eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge] at hg',
                    f'  simp only [TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq{val_eq_suffix}] at hg',
                    f'  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, Int.ofNat_eq_natCast, ge_iff_le, int_beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at hg',
                ])
            else:
                lines.extend([
                    f'  have hinv := hadm.valid',
                    f'  simp only [invariantsHold, Approved.model, {inv_ir_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context, eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge] at hinv',
                    f'  simp only [TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq] at hinv',
                    f'  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, Int.ofNat_eq_natCast, ge_iff_le, int_beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at hinv',
                    f'  simp only [Approved.rule_{ri}, {r_ir_simp}TypedMachine.eval, TypedMachine.context, eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge] at hg',
                    f'  simp only [TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq{val_eq_suffix}] at hg',
                    f'  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, Int.ofNat_eq_natCast, ge_iff_le, int_beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at hg',
                ])
            if not is_tmr:
                krow = ev_kinds[ei]
                lines.extend(_unpack_args_lines('  ', krow, prefix='v', bprefix='b'))
                ind = '  ' + '    ' * len(krow) + ('  ' if krow else '')
                if krow:
                    lines.append(f'{ind}simp only [argsMatchesIR] at hargs')
                    for fi_u, k_u in enumerate(krow):
                        _acc = 'hargs' if len(krow) == 1 else ('hargs' + '.2' * fi_u + ('.1' if fi_u < len(krow) - 1 else ''))
                        if k_u == 0:
                            lines.append(f'{ind}have _hevi64_{fi_u} : inI64 v{fi_u} := ({_acc}).2')
                        elif k_u == 1:
                            lines.append(f'{ind}have _hevb_eq_{fi_u} : v{fi_u} = (if fields.booleans {fi_u} then 1 else 0) := ({_acc}).1')
                            lines.append(f'{ind}have _hevb_r_{fi_u} : v{fi_u} = 0 ∨ v{fi_u} = 1 := ({_acc}).2')
                        elif k_u == 2:
                            lines.append(f'{ind}have _hevs0_{fi_u} : 0 ≤ v{fi_u} := ({_acc}).2.1')
                            lines.append(f'{ind}have _hevs1_{fi_u} : v{fi_u} < 4294967296 := ({_acc}).2.2')
                        elif k_u == 3:
                            lines.append(f'{ind}have _hevlen_{fi_u} : b{fi_u}.length ≤ {byte_cap} := ({_acc}).2')
                    lines.append(f'{ind}try simp only [hargs] at hg')
                    lines.append(f'{ind}try simp only [decide_eq_true_eq, ge_iff_le] at hinv hg')
                    args_lit = '[' + ', '.join(
                        (f'CExtVal.int v{fi}' if k in (0, 1, 2) else f'CExtVal.bytes b{fi}')
                        for fi, k in enumerate(krow)
                    ) + ']'
                    env_expr_local = f'(argsToEnv {args_lit})'
                else:
                    env_expr_local = '(argsToEnv [])'
            else:
                ind = '  '
                env_expr_local = 'emptyEnv'

            a_certs = cert_by_aidx.get(aidx, [])

            def _emit_cert_rws(p_ind: str) -> None:
                for c_k, cs in enumerate(a_certs):
                    lhs_s = _render_ext_cert_op(cs['lhs'])
                    rhs_s = _render_ext_cert_op(cs['rhs'])
                    if hinv_extract_ok:
                        cert_pf = f'(by unfold inI64 Int64Min Int64Max; first | exact ⟨by decide, by decide⟩ | exact ⟨by omega, by omega⟩ | (try simp only [{val_eq_rws}]; exact ⟨by omega, by omega⟩) | (rcases hinv with {hinv_rcases_pat}; try simp only [{val_eq_rws}]; exact ⟨by omega, by omega⟩))' if val_eq_rws else f'(by unfold inI64 Int64Min Int64Max; first | exact ⟨by decide, by decide⟩ | exact ⟨by omega, by omega⟩ | (rcases hinv with {hinv_rcases_pat}; exact ⟨by omega, by omega⟩))'
                    else:
                        cert_pf = f'(by unfold inI64 Int64Min Int64Max; first | exact ⟨by decide, by decide⟩ | (try simp only [{val_eq_rws}]; revert hinv hg; simp only [Value, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, and_assoc, and_imp]; intros; constructor <;> omega) | (constructor <;> omega))' if val_eq_rws else f'(by unfold inI64 Int64Min Int64Max; first | exact ⟨by decide, by decide⟩ | (revert hinv hg; simp only [Value, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, and_assoc, and_imp]; intros; constructor <;> omega) | (constructor <;> omega))'
                    if tag == 'fast':
                        eq_thm = {'add': 'fsaAddCertFast_eq_fsaAdd', 'sub': 'fsaSubCertFast_eq_fsaSub', 'mul': 'fsaMulCertFast_eq_fsaMul'}[cs['op']]
                        lines.append(f'{p_ind}have hcert_{c_k} := {eq_thm} {lhs_s} {rhs_s} {cert_pf} {cert_pf} {cert_pf}')
                        lines.append(f'{p_ind}try simp only [{val_eq_rws}] at hcert_{c_k}' if val_eq_rws else f'{p_ind}skip')
                        lines.append(f'{p_ind}rw [hcert_{c_k}.1]; try simp only [opt_some_bind, Option.bind_some]')
                    else:
                        if cs['op'] == 'mul':
                            lines.append(f'{p_ind}rw [fsaMul_no_overflow _ _ {cert_pf} {cert_pf} {cert_pf}]; try simp only [opt_some_bind, Option.bind_some]')
                        else:
                            no_ov = 'fsaAdd_no_overflow' if cs['op'] == 'add' else 'fsaSub_no_overflow'
                            lines.append(f'{p_ind}rw [{no_ov} _ _ {cert_pf}]; try simp only [opt_some_bind, Option.bind_some]')

            def _emit_lockstep_action_proof(p_ind: str) -> None:
                ir_acts = rdef.get('actions', [])
                byte_cap_int = _macro_int(parsed_by_mode[mode]['build_config']['macros'], f'{pfx_u}_BYTE_CAP', int(pb_m.get('byte_cap', model.get('byte_cap', 64))))
                helpers_m = pb_m['expr_helpers']
                byte_lits_m = pb_m['byte_literals']
                push_msgs_m = pb_m['push_msgs']
                etmpls_m = pb_m['etmpls']
                _tmp_low = _TimedExtLowerer(parsed_by_mode[mode])
                to_nat_lit_rws = ', '.join(f'show Int.toNat {n} = {n} from rfl' for n in sorted(set(bvar_caps + [0])))
                _I64_LO, _I64_HI = -(1 << 63), (1 << 63) - 1
                _SAFE_LO, _SAFE_HI = -(1 << 50), (1 << 50)

                def _ir_rng_from_invs() -> dict[int, tuple[int, int]]:
                    out_r: dict[int, tuple[int, int]] = {}
                    ir_to_c_s = {gi: ci for ci, gi in enumerate(svar_ir_slots)}
                    def _walk_inv(e: Any) -> None:
                        if not isinstance(e, dict): return
                        op = e.get('op')
                        args_i = e.get('args', [])
                        if op == 'and':
                            for a in args_i: _walk_inv(a)
                        elif op in ('ge', 'le') and len(args_i) == 2 and isinstance(args_i[0], dict) and 'var' in args_i[0] and isinstance(args_i[1], int):
                            vn = args_i[0]['var']
                            gi = var_to_ir_slot.get(vn)
                            if gi in ir_to_c_s and var_types[gi] == 'int':
                                ci = ir_to_c_s[gi]
                                lo, hi = out_r.get(ci, (_I64_LO, _I64_HI))
                                if op == 'ge': lo = max(lo, args_i[1])
                                else: hi = min(hi, args_i[1])
                                out_r[ci] = (lo, hi)
                    for inv in model.get('invariants', []):
                        _walk_inv(inv.get('assert'))
                    return {k: v for k, v in out_r.items() if v[0] > _I64_LO or v[1] < _I64_HI}

                def _ev_b_cap() -> int:
                    return byte_cap_int

                ev_guard_rng: dict[int, tuple[int, int]] = {}
                if not is_tmr and ev_kinds[ei]:
                    _ev_lo: dict[int, int] = {}
                    _ev_hi: dict[int, int] = {}
                    def _unwrap_helper(nd: Any, seen: frozenset[str] = frozenset()) -> Any:
                        while isinstance(nd, dict) and nd.get('kind') == 'helper_call':
                            cal = nd.get('callee', '')
                            if cal in seen or cal not in helpers_m:
                                break
                            hdef = helpers_m[cal]
                            non_ctx = [p for p in hdef.get('params', []) if p not in ('m', 'ev', 'rt')]
                            if non_ctx:
                                break
                            seen = seen | {cal}
                            nd = hdef['expr']
                        return nd
                    def _is_nonneg_expr(nd: Any, seen: frozenset[str] = frozenset()) -> bool:
                        u = _unwrap_helper(nd, seen)
                        if not isinstance(u, dict):
                            return False
                        return u.get('kind') == 'bytes_len' or (u.get('kind') == 'int' and int(u['value']) >= 0)
                    def _walk_guard_rng(nd: Any, seen: frozenset[str] = frozenset()) -> None:
                        u = _unwrap_helper(nd, seen)
                        if not isinstance(u, dict):
                            return
                        if u.get('kind') == 'binop':
                            op = u.get('op')
                            if op == 'and':
                                _walk_guard_rng(u.get('lhs'), seen)
                                _walk_guard_rng(u.get('rhs'), seen)
                                return
                            lh = _unwrap_helper(u.get('lhs'), seen)
                            rh = _unwrap_helper(u.get('rhs'), seen)
                            if not (isinstance(lh, dict) and isinstance(rh, dict)):
                                return
                            lk, rk = lh.get('kind'), rh.get('kind')
                            if lk == 'ev_i64' and rk == 'int':
                                sl_g, cv = int(lh['slot']), int(rh['value'])
                                if op == 'ge': _ev_lo[sl_g] = max(_ev_lo.get(sl_g, -10**18), cv)
                                elif op == 'gt': _ev_lo[sl_g] = max(_ev_lo.get(sl_g, -10**18), cv + 1)
                                elif op == 'le': _ev_hi[sl_g] = min(_ev_hi.get(sl_g, 10**18), cv)
                                elif op == 'lt': _ev_hi[sl_g] = min(_ev_hi.get(sl_g, 10**18), cv - 1)
                                elif op == 'eq':
                                    _ev_lo[sl_g] = max(_ev_lo.get(sl_g, -10**18), cv)
                                    _ev_hi[sl_g] = min(_ev_hi.get(sl_g, 10**18), cv)
                            elif lk == 'int' and rk == 'ev_i64':
                                cv, sl_g = int(lh['value']), int(rh['slot'])
                                if op == 'le': _ev_lo[sl_g] = max(_ev_lo.get(sl_g, -10**18), cv)
                                elif op == 'lt': _ev_lo[sl_g] = max(_ev_lo.get(sl_g, -10**18), cv + 1)
                                elif op == 'ge': _ev_hi[sl_g] = min(_ev_hi.get(sl_g, 10**18), cv)
                                elif op == 'gt': _ev_hi[sl_g] = min(_ev_hi.get(sl_g, 10**18), cv - 1)
                                elif op == 'eq':
                                    _ev_lo[sl_g] = max(_ev_lo.get(sl_g, -10**18), cv)
                                    _ev_hi[sl_g] = min(_ev_hi.get(sl_g, 10**18), cv)
                            elif op in ('le', 'lt') and rk == 'int' and lk in ('rt_arith', 'binop') and lh.get('op') == 'add':
                                al = _unwrap_helper(lh.get('lhs'), seen)
                                ar = _unwrap_helper(lh.get('rhs'), seen)
                                cv = int(rh['value']) - (1 if op == 'lt' else 0)
                                if isinstance(al, dict) and al.get('kind') == 'ev_i64' and _is_nonneg_expr(ar, seen):
                                    sl_g = int(al['slot'])
                                    _ev_hi[sl_g] = min(_ev_hi.get(sl_g, 10**18), cv)
                                elif isinstance(ar, dict) and ar.get('kind') == 'ev_i64' and _is_nonneg_expr(al, seen):
                                    sl_g = int(ar['slot'])
                                    _ev_hi[sl_g] = min(_ev_hi.get(sl_g, 10**18), cv)
                            elif op in ('ge', 'gt') and lk == 'int' and rk in ('rt_arith', 'binop') and rh.get('op') == 'add':
                                al = _unwrap_helper(rh.get('lhs'), seen)
                                ar = _unwrap_helper(rh.get('rhs'), seen)
                                cv = int(lh['value']) - (1 if op == 'gt' else 0)
                                if isinstance(al, dict) and al.get('kind') == 'ev_i64' and _is_nonneg_expr(ar, seen):
                                    sl_g = int(al['slot'])
                                    _ev_hi[sl_g] = min(_ev_hi.get(sl_g, 10**18), cv)
                                elif isinstance(ar, dict) and ar.get('kind') == 'ev_i64' and _is_nonneg_expr(al, seen):
                                    sl_g = int(ar['slot'])
                                    _ev_hi[sl_g] = min(_ev_hi.get(sl_g, 10**18), cv)
                    _gidx_r = tb_m['rule_gidx'][ri]
                    if 0 <= _gidx_r < len(pb_m['eval_guard']['guards']):
                        _walk_guard_rng(pb_m['eval_guard']['guards'][_gidx_r])
                    for _sl_g in sorted(set(_ev_lo) & set(_ev_hi)):
                        if _sl_g < len(ev_kinds[ei]) and ev_kinds[ei][_sl_g] == 0 and _ev_lo[_sl_g] <= _ev_hi[_sl_g]:
                            ev_guard_rng[_sl_g] = (_ev_lo[_sl_g], _ev_hi[_sl_g])

                def _calc_int_rng(e: dict[str, Any], sr: dict[int, tuple[int, int]], venv: dict[str, tuple[str, Any]]) -> tuple[int, int] | None:
                    k = e.get('kind', '')
                    if k == 'int':
                        v = int(e['value']); return (v, v)
                    if k == 'state_var':
                        sl = int(e['slot'])
                        if sl in sr: return sr[sl]
                        gi = svar_ir_slots[sl]
                        if var_types[gi] == 'bool': return (0, 1)
                        if var_types[gi] == 'seq32': return (0, 4294967295)
                        return None
                    if k == 'ev_i64':
                        sl = int(e['slot'])
                        if not is_tmr and sl in ev_guard_rng:
                            return ev_guard_rng[sl]
                        if not is_tmr and sl < len(ev_kinds[ei]):
                            if ev_kinds[ei][sl] == 1: return (0, 1)
                            if ev_kinds[ei][sl] == 2: return (0, 4294967295)
                        return None
                    if k == 'bytes_len':
                        ba = e['arg']
                        if ba.get('kind') == 'bvar': return (0, bvar_caps[int(ba['slot'])])
                        if ba.get('kind') == 'ev_bytes': return (0, _ev_b_cap())
                        if ba.get('kind') == 'bytes_empty': return (0, 0)
                        if ba.get('kind') == 'lit_bytes': return (int(ba['len']), int(ba['len']))
                        return (0, _ev_b_cap())
                    if k in ('fsa_rt_at', 'rt_at'): return (0, 255)
                    if k in ('fsa_rt_u16be', 'rt_u16be', 'fsa_rt_csum', 'rt_csum'): return (0, 65535)
                    if k in ('fsa_rt_u32be', 'rt_u32be', 'fsa_seq_add', 'fsa_seq_dist'): return (0, 4294967295)
                    if k in ('fsa_seq_lt', 'fsa_seq_le', 'fsa_seq_comparable'): return (0, 1)
                    if k == 'trunc_u': return (0, int(e['modulus']) - 1)
                    if k == 'bit_and':
                        rl = _calc_int_rng(e['lhs'], sr, venv)
                        rr = _calc_int_rng(e['rhs'], sr, venv)
                        if rr and rr[0] >= 0: return (0, rr[1])
                        if rl and rl[0] >= 0: return (0, rl[1])
                        return (0, 4294967295 if int(e.get('width', 64)) == 32 else (1 << 50))
                    if k == 'min':
                        rl = _calc_int_rng(e['lhs'], sr, venv)
                        rr = _calc_int_rng(e['rhs'], sr, venv)
                        if rl and rr: return (min(rl[0], rr[0]), min(rl[1], rr[1]))
                        return None
                    if k == 'ite':
                        rt = _calc_int_rng(e['then'], sr, venv)
                        rf = _calc_int_rng(e['else'], sr, venv)
                        if rt and rf: return (min(rt[0], rf[0]), max(rt[1], rf[1]))
                        return None
                    if k == 'unary':
                        if e['op'] == 'not': return (0, 1)
                        if e['op'] == 'neg':
                            ra = _calc_int_rng(e['arg'], sr, venv)
                            if ra: return (-ra[1], -ra[0])
                        return None
                    if k == 'rt_arith':
                        op = e['op']
                        rl = _calc_int_rng(e['lhs'], sr, venv)
                        rr = _calc_int_rng(e['rhs'], sr, venv)
                        if op == 'add' and rl and rr:
                            lo, hi = rl[0] + rr[0], rl[1] + rr[1]
                            return (lo, hi) if _SAFE_LO <= lo and hi <= _SAFE_HI else None
                        if op == 'sub' and rl and rr:
                            lo, hi = rl[0] - rr[1], rl[1] - rr[0]
                            return (lo, hi) if _SAFE_LO <= lo and hi <= _SAFE_HI else None
                        if op == 'mul' and rl and rr:
                            cands = [rl[0]*rr[0], rl[0]*rr[1], rl[1]*rr[0], rl[1]*rr[1]]
                            lo, hi = min(cands), max(cands)
                            return (lo, hi) if _SAFE_LO <= lo and hi <= _SAFE_HI else None
                        return None
                    if k == 'binop':
                        op = e['op']
                        if op in ('eq', 'ne', 'lt', 'le', 'gt', 'ge', 'and', 'or'): return (0, 1)
                        rl = _calc_int_rng(e['lhs'], sr, venv)
                        rr = _calc_int_rng(e['rhs'], sr, venv)
                        if op == 'add' and rl and rr:
                            lo, hi = rl[0] + rr[0], rl[1] + rr[1]
                            return (lo, hi) if _SAFE_LO <= lo and hi <= _SAFE_HI else None
                        if op == 'sub' and rl and rr:
                            lo, hi = rl[0] - rr[1], rl[1] - rr[0]
                            return (lo, hi) if _SAFE_LO <= lo and hi <= _SAFE_HI else None
                        if op == 'mul' and rl and rr:
                            cands = [rl[0]*rr[0], rl[0]*rr[1], rl[1]*rr[0], rl[1]*rr[1]]
                            lo, hi = min(cands), max(cands)
                            return (lo, hi) if _SAFE_LO <= lo and hi <= _SAFE_HI else None
                        if op == 'shr' and rl and rl[0] >= 0 and e['rhs'].get('kind') == 'int':
                            sh = int(e['rhs']['value'])
                            return (rl[0] >> sh, rl[1] >> sh)
                        if op == 'shl' and rl and rl[0] >= 0 and e['rhs'].get('kind') == 'int':
                            sh = int(e['rhs']['value'])
                            lo, hi = rl[0] << sh, rl[1] << sh
                            return (lo, hi) if hi <= _SAFE_HI else None
                    if k == 'helper_call' and e.get('callee') in helpers_m:
                        h = helpers_m[e['callee']]
                        if not h.get('locals'):
                            return _calc_int_rng(h['expr'], sr, venv)
                    return None

                # Local expression proof emitter using ONLY current `c`, `s`, `hrel` (and optional `_hr_{sl}`)
                _base_env_rw = (
                    'setExtSVar, setExtBVar, setExtActive, setExtTimer, setLocInt, setLocBytes, '
                    'setExtSVar_nowMs, setExtBVar_nowMs, setExtActive_nowMs, setExtTimer_nowMs, '
                    'argsToEnv, emptyEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, '
                    'Nat.reduceEqDiff, ↓reduceIte'
                )

                def _byteat_facts(x: dict[str, Any], venv: dict[str, tuple[str, Any]]) -> str:
                    facts: list[str] = []
                    seen_k: set[tuple[str, str]] = set()
                    def _render_b_min(bx: dict[str, Any]) -> str | None:
                        bk = bx.get('kind', '')
                        if bk == 'ev_bytes': return f'b{int(bx["slot"])}'
                        if bk == 'bvar': return f'(c.bvars {int(bx["slot"])})'
                        if bk == 'var':
                            rv = venv.get(bx.get('name', ''), ('', ('',)))[1]
                            if rv[0] == 'inline': return _render_b_min(rv[1])
                        return None
                    def _render_i_min(ix: dict[str, Any]) -> str | None:
                        ik = ix.get('kind', '')
                        if ik == 'int': return _lint(int(ix['value']))
                        if ik == 'state_var': return f'(c.svars {int(ix["slot"])})'
                        if ik == 'ev_i64': return f'v{int(ix["slot"])}'
                        if ik == 'var':
                            rv = venv.get(ix.get('name', ''), ('', ('',)))[1]
                            if rv[0] == 'inline': return _render_i_min(rv[1])
                        if ik in ('rt_arith', 'binop') and ix.get('op') in ('add', 'sub'):
                            ls = _render_i_min(ix['lhs'])
                            rs = _render_i_min(ix['rhs'])
                            if ls and rs:
                                return f'({ls} {"+" if ix["op"] == "add" else "-"} {rs})'
                        if ik == 'helper_call' and ix.get('callee') in helpers_m:
                            return _render_i_min(helpers_m[ix['callee']]['expr'])
                        return None
                    def _add_ba(bstr: str, ostr: str) -> None:
                        key = (bstr, ostr)
                        if key in seen_k: return
                        seen_k.add(key)
                        facts.append(f'have _hba_{len(facts)} := fsa_byteAt_range {bstr} ({ostr}); ')
                    def _walk_ba(ex: Any) -> None:
                        if not isinstance(ex, dict): return
                        ek = ex.get('kind', '')
                        if ek in ('fsa_rt_at', 'rt_at', 'fsa_rt_u16be', 'rt_u16be', 'fsa_rt_u32be', 'rt_u32be'):
                            bs = _render_b_min(ex['arg'])
                            off_node = ex['offset']
                            if bs and off_node.get('kind') == 'int':
                                base_o = int(off_node['value'])
                                span = 1 if ek in ('fsa_rt_at', 'rt_at') else (2 if ek in ('fsa_rt_u16be', 'rt_u16be') else 4)
                                for d in range(span):
                                    _add_ba(bs, _lint(base_o + d))
                            else:
                                os = _render_i_min(off_node)
                                if bs and os:
                                    span = 1 if ek in ('fsa_rt_at', 'rt_at') else (2 if ek in ('fsa_rt_u16be', 'rt_u16be') else 4)
                                    for d in range(span):
                                        _add_ba(bs, os if d == 0 else f'({os}) + {d}')
                        if ek == 'helper_call' and ex.get('callee') in helpers_m:
                            _walk_ba(helpers_m[ex['callee']]['expr'])
                        for vv in ex.values():
                            if isinstance(vv, dict): _walk_ba(vv)
                            elif isinstance(vv, list):
                                for it in vv: _walk_ba(it)
                    _walk_ba(x)
                    return ''.join(facts)

                def _ls_i64_pf(x: dict[str, Any], sr: dict[int, tuple[int, int]], sc_hyps: list[str], extra_hyps: list[str]) -> str:
                    _sc = (f'simp only [Bool.and_eq_true, Bool.not_eq_true\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le] at {" ".join(sc_hyps)}; ' if sc_hyps else '')
                    _ba = _byteat_facts(x, {})
                    return (
                        f'(by (try simp only [inI64, Int64Min, Int64Max, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, fsaMin_eq_min, int_min_def, Int.ofNat_eq_natCast, Nat.reduceEqDiff, Int.reduceAdd, Int.reduceSub] at *); '
                        f'{_sc}{_ba}'
                        f'first '
                        f'| decide '
                        f'| omega '
                        f'| grind '
                        f'| (constructor <;> (first | omega | (split <;> omega))) '
                        f'| (repeat (first | omega | (split <;> omega))) '
                        f'| (apply inI64_fsaShr_byteAt; omega) '
                        f'| (apply inI64_fsaShr_truncU) '
                        f'| assumption)'
                    )

                def _ls_cap_pf(x: dict[str, Any], venv: dict[str, tuple[str, Any]], extra_hyps: list[str]) -> str:
                    _hb_defs = ' '.join(f'have _hbcl_{bi} : (s.values.buffers {bvar_ir_slots[bi]}).length ≤ {bvar_caps[bi]} := hbv_{bi}.1 ▸ hbv_{bi}.2;' for bi in range(num_bvars))
                    _hb_ex = ' | '.join(f'exact hbv_{bi}.2' for bi in range(num_bvars))
                    _eh_l = (', ' + ', '.join(extra_hyps)) if extra_hyps else ''
                    return (
                        f'(by (try simp only [cModule_{tag}, {_base_env_rw}{_eh_l}, List.getD, List.getD_eq_getElem?_getD, Option.getD_some, {byte_slice_len_rws}, fsaSliceSub_len_le_count, '
                        f'fsaPack8_len, fsaPack16_len, fsaPack32_len, valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, '
                        f'ValueOps.pack8, ValueOps.pack16, ValueOps.pack32, List.flatten_cons, List.flatten_nil, '
                        f'List.length_append, List.length_cons, List.length_nil, apply_ite List.length, byteSlice, '
                        f'List.length_take, List.length_drop, {to_nat_lit_rws}, Nat.sub_zero, Int.toNat_natCast]); '
                        f'(try simp only [hargs]); '
                        f'all_goals (try ({_hb_defs} '
                        f'first | {_hb_ex} | omega | (repeat (first | omega | (split <;> omega))))))'
                    )

                _ls_sc = [0]
                def _nfsc() -> str:
                    nm = f'_lsc_{_ls_sc[0]}'; _ls_sc[0] += 1; return nm

                def _ls_b(x: dict[str, Any], venv: dict[str, tuple[str, Any]], sr: dict[int, tuple[int, int]], sc_hyps: list[str], extra_hyps: list[str]) -> str:
                    k = x['kind']
                    if k == 'bytes_empty': return '(evalExtB_lit_eq ([] : Bytes))'
                    if k == 'lit_bytes': return f'(evalExtB_lit_eq {_lbytes(byte_lits_m[x["name"]][:int(x["len"])])})'
                    if k == 'bvar': return f'(evalExtB_bvar_eq (m := c) {int(x["slot"])})'
                    if k == 'ev_bytes': return f'(evalExtB_evBytes_eq {int(x["slot"])})'
                    if k == 'var':
                        kv, rv = venv[x['name']]
                        if rv[0] == 'loc':
                            return f'(evalExtB_locBytes_eq {rv[1]})'
                        return _ls_b(rv[1], rv[2], sr, sc_hyps, extra_hyps)
                    if k == 'rt_slice':
                        return f'(evalExtB_rtSlice_eq {_ls_b(x["arg"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["offset"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["count"], venv, sr, sc_hyps, extra_hyps)} {_ls_cap_pf(x["arg"], venv, extra_hyps)})'
                    if k in ('rt_concat', 'concatv'):
                        bl = 'evalExtBList_nil'
                        for p in reversed(x['parts']):
                            bl = f'(evalExtBList_cons {_ls_b(p, venv, sr, sc_hyps, extra_hyps)} {bl})'
                        return f'(evalExtB_concatv_eq {bl} {_ls_cap_pf(x, venv, extra_hyps)})'
                    if k in ('pack8', 'pack16', 'pack32'):
                        return f'(evalExtB_{k}_eq {_ls_i(x["arg"], venv, sr, sc_hyps, extra_hyps)})'
                    if k == 'ite':
                        h1 = _nfsc(); h2 = _nfsc()
                        return f'(evalExtB_iteB_sc {_ls_p(x["cond"], venv, sr, sc_hyps, extra_hyps)} (fun {h1} => {_ls_b(x["then"], venv, sr, sc_hyps + [h1], extra_hyps)}) (fun {h2} => {_ls_b(x["else"], venv, sr, sc_hyps + [h2], extra_hyps)}))'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        return _ls_b(h['expr'], sub_v, sr, sc_hyps, extra_hyps)
                    raise ValueError(f'Lockstep unsupported byte expr: {x}')

                def _ls_p(x: dict[str, Any], venv: dict[str, tuple[str, Any]], sr: dict[int, tuple[int, int]], sc_hyps: list[str], extra_hyps: list[str]) -> str:
                    k = x['kind']
                    if k == 'int' and int(x['value']) == 1:
                        return 'evalExtI_lit_true'
                    if k == 'state_var':
                        return f'(evalExtI_svar_bool {int(x["slot"])} hsv_{int(x["slot"])}.1)'
                    if k == 'ev_i64':
                        sl = int(x['slot'])
                        if not is_tmr and sl < len(ev_kinds[ei]) and ev_kinds[ei][sl] == 1:
                            return f'(evalExtI_evInt_bool (pb := fields.booleans {sl}) {sl} (by simp [argsToEnv, hargs]))'
                        return f'(evalExtI_evInt_bool {sl} (by simp [argsToEnv, hargs]))'
                    if k == 'var':
                        kv, rv = venv[x['name']]
                        if rv[0] == 'inline':
                            return _ls_p(rv[1], rv[2], sr, sc_hyps, extra_hyps)
                        return f'(evalExtI_svar_bool {rv[1]} rfl)'
                    if k == 'unary' and x['op'] == 'not':
                        return f'(evalExtI_not_bool {_ls_p(x["arg"], venv, sr, sc_hyps, extra_hyps)})'
                    if k == 'binop':
                        op = x['op']
                        if op == 'and':
                            hn = _nfsc()
                            return f'(evalExtI_and_bool_sc {_ls_p(x["lhs"], venv, sr, sc_hyps, extra_hyps)} (fun {hn} => {_ls_p(x["rhs"], venv, sr, sc_hyps + [hn], extra_hyps)}))'
                        if op == 'or':
                            hn = _nfsc()
                            return f'(evalExtI_or_bool_sc {_ls_p(x["lhs"], venv, sr, sc_hyps, extra_hyps)} (fun {hn} => {_ls_p(x["rhs"], venv, sr, sc_hyps + [hn], extra_hyps)}))'
                        if op in ('eq', 'ne', 'le', 'ge', 'lt', 'gt'):
                            return f'(evalExtI_{op}_bool {_ls_i(x["lhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["rhs"], venv, sr, sc_hyps, extra_hyps)})'
                    if k == 'slice_eq':
                        return f'(evalExtI_sliceEq_bool {_ls_b(x["lhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_b(x["rhs"], venv, sr, sc_hyps, extra_hyps)})'
                    if k == 'ite':
                        h1 = _nfsc(); h2 = _nfsc()
                        return f'(evalExtI_ite_bool_sc {_ls_p(x["cond"], venv, sr, sc_hyps, extra_hyps)} (fun {h1} => {_ls_p(x["then"], venv, sr, sc_hyps + [h1], extra_hyps)}) (fun {h2} => {_ls_p(x["else"], venv, sr, sc_hyps + [h2], extra_hyps)}))'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        inner = _ls_p(h['expr'], sub_v, sr, sc_hyps, extra_hyps)
                        return f'(evalExtI_memo_bool {h["memo_slot"]} {inner})' if h.get('memo_slot') is not None else inner
                    raise ValueError(f'Lockstep unsupported bool expr: {x}')

                def _ls_i(x: dict[str, Any], venv: dict[str, tuple[str, Any]], sr: dict[int, tuple[int, int]], sc_hyps: list[str], extra_hyps: list[str]) -> str:
                    k = x['kind']
                    _eh = (', ' + ', '.join(extra_hyps)) if extra_hyps else ''
                    if k == 'int': return f'(evalExtI_lit_eq (m := c) {_lint(int(x["value"]))})'
                    if k == 'state_var': return f'(evalExtI_svar_eq (m := c) {int(x["slot"])})'
                    if k == 'ev_i64': return f'(evalExtI_evInt_eq (m := c) {int(x["slot"])})'
                    if k == 'var':
                        kv, rv = venv[x['name']]
                        if rv[0] == 'loc':
                            return f'(evalExtI_locInt_eq {rv[1]})'
                        return _ls_i(rv[1], rv[2], sr, sc_hyps, extra_hyps)
                    if k == 'bytes_len':
                        return f'(evalExtI_bytesLen_eq {_ls_b(x["arg"], venv, sr, sc_hyps, extra_hyps)})'
                    if k in ('fsa_rt_at', 'rt_at'):
                        return f'(evalExtI_rtAt_eq {_ls_b(x["arg"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["offset"], venv, sr, sc_hyps, extra_hyps)} {_ls_cap_pf(x["arg"], venv, extra_hyps)})'
                    if k in ('fsa_rt_u16be', 'rt_u16be'):
                        return f'(evalExtI_rtU16be_eq {_ls_b(x["arg"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["offset"], venv, sr, sc_hyps, extra_hyps)} {_ls_cap_pf(x["arg"], venv, extra_hyps)} (by (try simp only [inI64, Int64Min, Int64Max, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, fsaMin_eq_min, int_min_def, Int.reduceAdd, Int.reduceSub]); first | omega | (repeat (first | omega | (split <;> omega)))))'
                    if k in ('fsa_rt_u32be', 'rt_u32be'):
                        _off_ok = f'(by (try simp only [inI64, Int64Min, Int64Max, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, fsaMin_eq_min, int_min_def, Int.reduceAdd, Int.reduceSub]); first | omega | (repeat (first | omega | (split <;> omega))))'
                        return f'(evalExtI_rtU32be_eq {_ls_b(x["arg"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["offset"], venv, sr, sc_hyps, extra_hyps)} {_ls_cap_pf(x["arg"], venv, extra_hyps)} {_off_ok} {_off_ok} {_off_ok})'
                    if k == 'rt_arith':
                        op = x['op']
                        _sum_pf = f'(by (try simp only [inI64, Int64Min, Int64Max, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, fsaMin_eq_min, int_min_def, Int.ofNat_eq_natCast, Int.reduceAdd, Int.reduceSub, Int.reduceMul]); ' + (f'(try simp only [Bool.and_eq_true, Bool.not_eq_true\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le] at {" ".join(sc_hyps)}); ' if sc_hyps else '') + f'{_byteat_facts(x, venv)}first | omega | (repeat (first | omega | (split <;> omega))))'
                        if op == 'add':
                            fn = 'evalExtI_rtAdd_eq' if not x.get('certified') else ('evalExtI_rtAddCert_strict rfl' if tag == 'strict' else 'evalExtI_rtAddCert_fast rfl')
                            return f'({fn} {_ls_i(x["lhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["rhs"], venv, sr, sc_hyps, extra_hyps)} {_sum_pf})'
                        if op == 'sub':
                            fn = 'evalExtI_rtSub_eq' if not x.get('certified') else ('evalExtI_rtSubCert_strict rfl' if tag == 'strict' else 'evalExtI_rtSubCert_fast rfl')
                            return f'({fn} {_ls_i(x["lhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["rhs"], venv, sr, sc_hyps, extra_hyps)} {_sum_pf})'
                        if op == 'mul':
                            fn = 'evalExtI_rtMul_eq' if not x.get('certified') else ('evalExtI_rtMulCert_strict rfl' if tag == 'strict' else 'evalExtI_rtMulCert_fast rfl')
                            return f'({fn} {_ls_i(x["lhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["rhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_i64_pf(x["lhs"], sr, sc_hyps, extra_hyps)} {_ls_i64_pf(x["rhs"], sr, sc_hyps, extra_hyps)} {_sum_pf})'
                    if k == 'binop':
                        op = x['op']
                        if op in ('and', 'or', 'eq', 'ne', 'lt', 'le', 'gt', 'ge'):
                            return _ls_p(x, venv, sr, sc_hyps, extra_hyps)
                        if op in ('add', 'sub', 'mul'):
                            _sum_pf = f'(by (try simp only [inI64, Int64Min, Int64Max, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, fsaMin_eq_min, int_min_def, Int.ofNat_eq_natCast, Int.reduceAdd, Int.reduceSub, Int.reduceMul]); ' + (f'(try simp only [Bool.and_eq_true, Bool.not_eq_true\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le] at {" ".join(sc_hyps)}); ' if sc_hyps else '') + f'{_byteat_facts(x, venv)}first | omega | (repeat (first | omega | (split <;> omega))))'
                            return f'(evalExtI_{op}_eq {_ls_i(x["lhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["rhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_i64_pf(x["lhs"], sr, sc_hyps, extra_hyps)} {_ls_i64_pf(x["rhs"], sr, sc_hyps, extra_hyps)} {_sum_pf})'
                        if op == 'bit_or':
                            return f'(evalExtI_bitOr_eq {_ls_i(x["lhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["rhs"], venv, sr, sc_hyps, extra_hyps)})'
                        if op == 'shr' and x['rhs'].get('kind') == 'int':
                            return f'(evalExtI_shr_eq {int(x["rhs"]["value"])} {_ls_i(x["lhs"], venv, sr, sc_hyps, extra_hyps)})'
                        if op == 'shl' and x['rhs'].get('kind') == 'int':
                            return f'(evalExtI_shl_eq {int(x["rhs"]["value"])} {_ls_i(x["lhs"], venv, sr, sc_hyps, extra_hyps)})'
                    if k == 'unary':
                        if x['op'] == 'not': return _ls_p(x, venv, sr, sc_hyps, extra_hyps)
                        if x['op'] == 'neg': return f'(evalExtI_neg_eq {_ls_i(x["arg"], venv, sr, sc_hyps, extra_hyps)} {_ls_i64_pf(x, sr, sc_hyps, extra_hyps)})'
                    if k == 'min':
                        return f'(evalExtI_min_eq {_ls_i(x["lhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["rhs"], venv, sr, sc_hyps, extra_hyps)})'
                    if k == 'trunc_u':
                        return f'(evalExtI_truncU_eq {int(x["modulus"])} {_ls_i(x["arg"], venv, sr, sc_hyps, extra_hyps)})'
                    if k == 'bit_and':
                        fn = 'evalExtI_bitAndU32_eq' if int(x.get('width', 64)) == 32 else 'evalExtI_bitAndU64_eq'
                        return f'({fn} {_ls_i(x["lhs"], venv, sr, sc_hyps, extra_hyps)} {_ls_i(x["rhs"], venv, sr, sc_hyps, extra_hyps)})'
                    if k == 'fsa_rt_csum':
                        return f'(evalExtI_rtCsum_eq {_ls_b(x["arg"], venv, sr, sc_hyps, extra_hyps)} {_ls_cap_pf(x["arg"], venv, extra_hyps)})'
                    if k == 'slice_eq':
                        return _ls_p(x, venv, sr, sc_hyps, extra_hyps)
                    if k == 'ite':
                        h1 = _nfsc(); h2 = _nfsc()
                        return f'(evalExtI_ite_int_sc {_ls_p(x["cond"], venv, sr, sc_hyps, extra_hyps)} (fun {h1} => {_ls_i(x["then"], venv, sr, sc_hyps + [h1], extra_hyps)}) (fun {h2} => {_ls_i(x["else"], venv, sr, sc_hyps + [h2], extra_hyps)}))'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        inner = _ls_i(h['expr'], sub_v, sr, sc_hyps, extra_hyps)
                        return f'(evalExtI_memo_int {h["memo_slot"]} {inner})' if h.get('memo_slot') is not None else inner
                    raise ValueError(f'Lockstep unsupported int expr: {x}')

                # Event args are already unpacked by the caller (`rule_{ri}_refines_{tag}`).
                if not is_tmr and ev_kinds[ei]:
                    env_expr_local = '(argsToEnv [' + ', '.join(
                        (f'CExtVal.int v{fi}' if fk in (0, 1, 2) else f'CExtVal.bytes b{fi}')
                        for fi, fk in enumerate(ev_kinds[ei])
                    ) + '])'
                else:
                    env_expr_local = '(argsToEnv [])' if not is_tmr else env_expr

                lines.append(f'{p_ind}have hrel_0 : ExtTimedStateRelM {c_base} {s_base} := ' +
                             (f'rel_cancel_timer _ _ {firing_ti} (rel_set_now c s nowMs hrel hni64) (by decide)'
                              if is_tmr else 'rel_set_now c s nowMs hrel hni64'))
                inv_sr = _ir_rng_from_invs()
                cur_sr: dict[int, tuple[int, int]] = dict(inv_sr)
                cur_rhyps: dict[int, str] = {}
                for ci_r, (lo_r, hi_r) in sorted(inv_sr.items()):
                    rn = f'_lhr_0_{ci_r}'
                    gi_r = svar_ir_slots[ci_r]
                    lines.append(f'{p_ind}have {rn} : {lo_r} ≤ ({c_base}).svars {ci_r} ∧ ({c_base}).svars {ci_r} ≤ {hi_r} := by')
                    lines.append(f'{p_ind}  have _hi_0 := ' + ('hinv_to_facts s hadm.valid' if hinv_extract_ok else 'hadm.valid'))
                    lines.append(f'{p_ind}  have _hsv_r := hsv_{ci_r}.1')
                    lines.append(f'{p_ind}  have _hsv_i64_r := hsv_{ci_r}.2; unfold inI64 Int64Min Int64Max at _hsv_i64_r')
                    lines.append(f'{p_ind}  dsimp only [setExtActive]; rw [_hsv_r] at *; omega')
                    cur_rhyps[ci_r] = rn

                def _ir_blen_from_invs() -> dict[int, int]:
                    out_b: dict[int, int] = {}
                    ir_to_c_b = {gi: ci for ci, gi in enumerate(bvar_ir_slots)}
                    def _walk_binv(e: Any) -> None:
                        if not isinstance(e, dict): return
                        op = e.get('op')
                        ai = e.get('args', [])
                        if op == 'and':
                            for a in ai: _walk_binv(a)
                        elif op == 'le' and len(ai) == 2 and isinstance(ai[0], dict) and ai[0].get('op') in ('len', 'bytes_len') and isinstance(ai[1], int):
                            la = ai[0].get('args', [])
                            if len(la) == 1 and isinstance(la[0], dict) and 'var' in la[0]:
                                gi = var_to_ir_slot.get(la[0]['var'])
                                if gi in ir_to_c_b:
                                    ci = ir_to_c_b[gi]
                                    if ai[1] < bvar_caps[ci]:
                                        out_b[ci] = min(out_b.get(ci, ai[1]), ai[1])
                    for inv in model.get('invariants', []):
                        _walk_binv(inv.get('assert'))
                    return out_b

                def _ir_beq_from_invs() -> dict[int, int]:
                    out_eq: dict[int, int] = {}
                    ir_to_c_b = {gi: ci for ci, gi in enumerate(bvar_ir_slots)}
                    def _walk_beq(e: Any) -> None:
                        if not isinstance(e, dict): return
                        op = e.get('op')
                        ai = e.get('args', [])
                        if op == 'and':
                            for a in ai: _walk_beq(a)
                        elif op == 'eq' and len(ai) == 2 and isinstance(ai[0], dict) and ai[0].get('op') in ('len', 'bytes_len') and isinstance(ai[1], int):
                            la = ai[0].get('args', [])
                            if len(la) == 1 and isinstance(la[0], dict) and 'var' in la[0]:
                                gi = var_to_ir_slot.get(la[0]['var'])
                                if gi in ir_to_c_b:
                                    out_eq[ir_to_c_b[gi]] = ai[1]
                    for inv in model.get('invariants', []):
                        _walk_beq(inv.get('assert'))
                    return out_eq

                inv_bl = _ir_blen_from_invs()
                inv_beq = _ir_beq_from_invs()
                cur_bl: dict[int, int] = dict(inv_bl)
                cur_bhyps: dict[int, str] = {}
                cur_beq: dict[int, int] = dict(inv_beq)
                cur_beq_hyps: dict[int, str] = {}
                for ci_b, cap_b in sorted(inv_bl.items()):
                    bn = f'_lhbl_0_{ci_b}'
                    lines.append(f'{p_ind}have {bn} : (({c_base}).bvars {ci_b}).length ≤ {cap_b} := by')
                    lines.append(f'{p_ind}  have _hi_0 := ' + ('hinv_to_facts s hadm.valid' if hinv_extract_ok else 'hadm.valid'))
                    lines.append(f'{p_ind}  have _hbv_r := hbv_{ci_b}.1')
                    lines.append(f'{p_ind}  dsimp only [setExtActive]; rw [_hbv_r]; omega')
                    cur_bhyps[ci_b] = bn
                for ci_b, eq_b in sorted(inv_beq.items()):
                    bn = f'_lhbeq_0_{ci_b}'
                    lines.append(f'{p_ind}have {bn} : (({c_base}).bvars {ci_b}).length = {eq_b} := by')
                    lines.append(f'{p_ind}  have _hi_0 := ' + ('hinv_to_facts s hadm.valid' if hinv_extract_ok else 'hadm.valid'))
                    lines.append(f'{p_ind}  have _hbv_r := hbv_{ci_b}.1')
                    lines.append(f'{p_ind}  dsimp only [setExtActive]; rw [_hbv_r]; omega')
                    cur_beq_hyps[ci_b] = bn

                _ls_pfx = 'ls_bc_' if has_bc_r else 'ls_'
                def _ls_goal_body(c_act_expr: str, ir_act_expr: str, c_st: str, s_st: str, env_st: str, em_st: str, iem_st: str) -> list[str]:
                    if has_bc_r:
                        return [
                            f'∃ cf emf e sf iemf,',
                            f'  evalExtStmts cfg_{tag} cModule_{tag} {c_st} {env_st} {em_st} FSA_OK {c_act_expr} = some (cf, emf, e) ∧',
                            f'  ((e = FSA_OK ∧ TypedMachine.work {ir_act_expr} {s_st} {fields_expr} {iem_st} = .ok (sf, iemf) ∧ (ExtTimedStateRelM {{ cf with state := {to_st} }} {{ sf with state := Approved.rule_{ri}.target }} ∧ emitsMatchIR emf iemf ∧ sf.now = nowMs ∧ invariantsHold Approved.model {{ sf with state := Approved.rule_{ri}.target }} = true)) ∨ e = FSA_ERR_BYTE_CAP)',
                        ]
                    return [
                        f'∃ cf emf sf iemf,',
                        f'  evalExtStmts cfg_{tag} cModule_{tag} {c_st} {env_st} {em_st} FSA_OK {c_act_expr} = some (cf, emf, FSA_OK) ∧',
                        f'  TypedMachine.work {ir_act_expr} {s_st} {fields_expr} {iem_st} = .ok (sf, iemf) ∧',
                        f'  (ExtTimedStateRelM {{ cf with state := {to_st} }} {{ sf with state := Approved.rule_{ri}.target }} ∧ emitsMatchIR emf iemf ∧ sf.now = nowMs ∧ invariantsHold Approved.model {{ sf with state := Approved.rule_{ri}.target }} = true)',
                    ]

                lines.append(f'{p_ind}have _hls_all : ' + (
                    f'∃ cf emf e sf iemf,\n'
                    f'{p_ind}    evalExtStmts cfg_{tag} cModule_{tag} {c_base} {env_expr_local} [] FSA_OK (cModule_{tag}.actions.getD {aidx} []) = some (cf, emf, e) ∧\n'
                    f'{p_ind}    ((e = FSA_OK ∧ TypedMachine.work Approved.rule_{ri}.actions (withoutFiring {{ s with now := nowMs }} {firing_lean}) {fields_expr} [] = .ok (sf, iemf) ∧\n'
                    f'{p_ind}      (ExtTimedStateRelM {{ cf with state := {to_st} }} {{ sf with state := Approved.rule_{ri}.target }} ∧ emitsMatchIR emf iemf ∧ sf.now = nowMs ∧ invariantsHold Approved.model {{ sf with state := Approved.rule_{ri}.target }} = true)) ∨ e = FSA_ERR_BYTE_CAP) := by'
                    if has_bc_r else
                    f'∃ cf emf sf iemf,\n'
                    f'{p_ind}    evalExtStmts cfg_{tag} cModule_{tag} {c_base} {env_expr_local} [] FSA_OK (cModule_{tag}.actions.getD {aidx} []) = some (cf, emf, FSA_OK) ∧\n'
                    f'{p_ind}    TypedMachine.work Approved.rule_{ri}.actions (withoutFiring {{ s with now := nowMs }} {firing_lean}) {fields_expr} [] = .ok (sf, iemf) ∧\n'
                    f'{p_ind}    (ExtTimedStateRelM {{ cf with state := {to_st} }} {{ sf with state := Approved.rule_{ri}.target }} ∧ emitsMatchIR emf iemf ∧ sf.now = nowMs ∧ invariantsHold Approved.model {{ sf with state := Approved.rule_{ri}.target }} = true) := by'
                ))
                w_ind = p_ind + '  '
                lines.append(f'{w_ind}have _h_em : emitsMatchIR ([] : List CEmit) ([] : List TypedMachine.Message) := emitsMatchIR_nil')
                lines.append(f'{w_ind}have _h_now : ({s_base}).now = nowMs := by simp [cancelTimer]')
                _gen_at = ' '.join(['hrel_0', '_h_em', '_h_now'] + list(cur_rhyps.values()) + list(cur_bhyps.values()) + list(cur_beq_hyps.values()))
                lines.append(f'{w_ind}generalize _hc_0 : ({c_base}) = c, _hs_0 : ({s_base}) = s, _hem_0 : ([] : List CEmit) = em, _hiem_0 : ([] : List TypedMachine.Message) = iem at {_gen_at} ⊢')
                lines.append(f'{w_ind}clear _hc_0 _hs_0 _hem_0 _hiem_0 ' + ' '.join([f'hsv_{ci}' for ci in range(num_svars)] + [f'hbv_{ci}' for ci in range(num_bvars)] + [f'hsv_i64_{ci}' for ci, gi in enumerate(svar_ir_slots) if var_types[gi] == 'int'] + [f'hbv_len_{ci}' for ci in range(num_bvars)]))
                lines.append(f'{w_ind}rename ExtTimedStateRelM c s => hrel')

                _ev_rt_bds: list[tuple[str, str]] = []
                if not is_tmr and ev_kinds[ei]:
                    _seen_ev_rt: set[str] = set()
                    def _ev_only_expr(nd: Any, seen_h: frozenset[str] = frozenset()) -> str | None:
                        if not isinstance(nd, dict):
                            return None
                        nk = nd.get('kind', '')
                        if nk == 'int':
                            return _lint(int(nd['value']))
                        if nk == 'ev_i64':
                            sl_e = int(nd['slot'])
                            return f'v{sl_e}' if sl_e < len(ev_kinds[ei]) and ev_kinds[ei][sl_e] in (0, 2) else None
                        if nk == 'ev_bytes':
                            return f'b{int(nd["slot"])}'
                        if nk == 'bytes_len':
                            a_e = _ev_only_expr(nd.get('arg'), seen_h)
                            return f'Int.ofNat ({a_e}).length' if a_e else None
                        if nk == 'rt_slice':
                            a_e = _ev_only_expr(nd.get('arg'), seen_h)
                            o_e = _ev_only_expr(nd.get('offset'), seen_h)
                            c_e = _ev_only_expr(nd.get('count'), seen_h)
                            return f'(byteSlice {a_e} {o_e} {c_e})' if (a_e and o_e and c_e) else None
                        if nk == 'rt_arith' and nd.get('op') in ('add', 'sub', 'mul'):
                            l_e = _ev_only_expr(nd.get('lhs'), seen_h)
                            r_e = _ev_only_expr(nd.get('rhs'), seen_h)
                            op_s = {'add': '+', 'sub': '-', 'mul': '*'}[nd['op']]
                            return f'({l_e} {op_s} {r_e})' if (l_e and r_e) else None
                        if nk == 'helper_call':
                            cal = nd.get('callee', '')
                            if cal in helpers_m and cal not in seen_h:
                                return _ev_only_expr(helpers_m[cal]['expr'], seen_h | {cal})
                        return None
                    def _walk_ev_rt(nd: Any, seen_h: frozenset[str] = frozenset()) -> None:
                        if not isinstance(nd, dict):
                            return
                        nk = nd.get('kind', '')
                        if nk == 'helper_call':
                            cal = nd.get('callee', '')
                            if cal in helpers_m and cal not in seen_h:
                                _walk_ev_rt(helpers_m[cal]['expr'], seen_h | {cal})
                            for aa in nd.get('args', []):
                                _walk_ev_rt(aa, seen_h)
                            return
                        if nk == 'rt_arith' and nd.get('op') in ('add', 'sub', 'mul'):
                            ex_s = _ev_only_expr(nd, seen_h)
                            if ex_s and ex_s not in _seen_ev_rt:
                                _seen_ev_rt.add(ex_s)
                                nm_e = f'_hev_rt_{len(_ev_rt_bds)}'
                                _ev_rt_bds.append((nm_e, f'(-9223372036854775808 : Int) ≤ {ex_s} ∧ {ex_s} ≤ (9223372036854775807 : Int)'))
                        for vv in nd.values():
                            if isinstance(vv, dict):
                                _walk_ev_rt(vv, seen_h)
                            elif isinstance(vv, list):
                                for it in vv:
                                    _walk_ev_rt(it, seen_h)
                    for _st_ev in acts_ast:
                        _walk_ev_rt(_st_ev)
                    for _sl_g, (_lo_g, _hi_g) in sorted(ev_guard_rng.items()):
                        _ev_rt_bds.append((f'_hev_rng_{_sl_g}', f'{_lint(_lo_g)} ≤ v{_sl_g} ∧ v{_sl_g} ≤ {_lint(_hi_g)}'))
                    for _nm_e, _prop_e in _ev_rt_bds:
                        lines.append(f'{w_ind}have {_nm_e} : {_prop_e} := by (try simp only [Int.ofNat_eq_natCast] at *); omega')

                def _ls_extra_hyps() -> list[str]:
                    return list(cur_rhyps.values()) + [nm for nm, _ in _ev_rt_bds]

                def _ls_unpack_str(ind_u: str) -> list[str]:
                    out_u: list[str] = []
                    for ci_u, gi_u in enumerate(svar_ir_slots):
                        proj = 'hrel.2.2.2.1' if num_svars == 1 else ('hrel.2.2.2.1' + '.2' * ci_u + ('.1' if ci_u < num_svars - 1 else ''))
                        out_u.append(f'{ind_u}have hsv_{ci_u} : {_svar_prop_type(ci_u, gi_u)} := {proj}')
                    for ci_u, gi_u in enumerate(bvar_ir_slots):
                        proj = 'hrel.2.2.2.2.1' if num_bvars == 1 else ('hrel.2.2.2.2.1' + '.2' * ci_u + ('.1' if ci_u < num_bvars - 1 else ''))
                        out_u.append(f'{ind_u}have hbv_{ci_u} : c.bvars {ci_u} = s.values.buffers {gi_u} ∧ (c.bvars {ci_u}).length ≤ {bvar_caps[ci_u]} := {proj}')
                    return out_u

                # Pre-split Approved.rule_{ri} actions so each lockstep step only unfolds its own e* refs (~20x speedup!)
                _rule_body_txt = _def_bodies.get(f'rule_{ri}', '')
                _act_m = re.search(r'actions := \[(.*)\]\s*\}', _rule_body_txt, re.S)
                _per_act_ir_simp: list[str] = []
                if _act_m:
                    _raw_parts = _act_m.group(1).split('FormalSpecAgent.TypedMachine.Action.')
                    for _rp in _raw_parts[1:]:
                        _eroots = [nm for nm in _ident_re.findall(_rp) if nm.startswith('e') and nm in _def_bodies]
                        _per_act_ir_simp.append(_scoped_ir_simp(_eroots))

                def _ir_rws_for(step_idx: int) -> str:
                    _s_ir = _per_act_ir_simp[step_idx] if step_idx < len(_per_act_ir_simp) else r_ir_simp
                    return (
                        f'argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, '
                        f'TypedMachine.eval, TypedMachine.context, {_s_ir}TypedIR.eval, TypedIR.getValue, Value, '
                        f'eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_minimum_eq, eval_choose_eq, '
                        f'eval_intLe_as_ge, eval_intGe_as_le, eval_add_eq, eval_sub_eq, eval_mul_eq, '
                        f'equalValue_int_eq, equalValue_oct_eq, int_min_def, fsaMin_eq_min, '
                        f'byteSlice, List.length_take, List.length_drop, List.length_cons, List.length_nil, '
                        f'List.drop_zero, Int.ofNat_eq_natCast, Int.add_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceMul, '
                        f'Int.reduceDiv, Int.reduceMod, Int.reduceToNat, {to_nat_lit_rws}, Nat.sub_zero, '
                        f'ge_iff_le, int_beq_eq_decide, decide_true_eq_prop, decide_false_eq_not, '
                        f'Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, '
                        f'fsaBitAndU32_255_trunc_eq_byteAt3, fsaBitAndU32_255_shr8_trunc_eq_byteAt2, '
                        f'fsaBitAndU32_255_shr16_trunc_eq_byteAt1, fsaBitAndU32_255_shr24_trunc_eq_byteAt0, '
                        f'byteAt_pack8_0, byteAt_pack16_0, byteAt_pack16_1, byteAt_pack32_0, byteAt_pack32_1, byteAt_pack32_2, byteAt_pack32_3, '
                        f'↓reduceIte'
                    )
                _cur_env_name = 'env'
                _loc_counter = [0, 0]

                nonlocal _rule_insert_pos
                _LS_CHUNK = 24
                _use_chunks = len(acts_ast) > _LS_CHUNK
                _ev_arg_decls: list[str] = []
                _ev_arg_vals: list[str] = []
                _ev_arg_lits: list[str] = []
                if not is_tmr and ev_kinds[ei]:
                    for _fi, _fk in enumerate(ev_kinds[ei]):
                        if _fk in (0, 1, 2):
                            _ev_arg_decls.append(f'(v{_fi} : Int)')
                            _ev_arg_vals.append(f'v{_fi}')
                            _ev_arg_lits.append(f'CExtVal.int v{_fi}')
                        else:
                            _ev_arg_decls.append(f'(b{_fi} : Bytes)')
                            _ev_arg_vals.append(f'b{_fi}')
                            _ev_arg_lits.append(f'CExtVal.bytes b{_fi}')

                def _bc_err_i(x: dict[str, Any], venv: dict[str, tuple[str, Any]]) -> str:
                    k = x['kind']
                    if k == 'int': return f'(evalExtI_lit_err {_lint(int(x["value"]))})'
                    if k == 'state_var': return f'(evalExtI_svar_err {int(x["slot"])})'
                    if k == 'ev_i64': return f'(evalExtI_evInt_err {int(x["slot"])})'
                    if k == 'var':
                        kv, rv = venv[x['name']]
                        if rv[0] == 'loc': return f'(evalExtI_locInt_err {rv[1]})'
                        return _bc_err_i(rv[1], rv[2])
                    if k == 'bytes_len': return f'(evalExtI_bytesLen_err {_bc_err_b(x["arg"], venv)})'
                    if k == 'unary' and x['op'] == 'not': return f'(evalExtI_notE_err {_bc_err_i(x["arg"], venv)})'
                    if k == 'min': return f'(evalExtI_min_err {_bc_err_i(x["lhs"], venv)} {_bc_err_i(x["rhs"], venv)})'
                    if k == 'rt_arith' and x['op'] == 'add': return f'(evalExtI_rtAdd_err_any _hbc_ne {_bc_err_i(x["lhs"], venv)} {_bc_err_i(x["rhs"], venv)})'
                    if k == 'rt_arith' and x['op'] == 'sub': return f'(evalExtI_rtSub_err_any _hbc_ne {_bc_err_i(x["lhs"], venv)} {_bc_err_i(x["rhs"], venv)})'
                    if k == 'binop' and x['op'] == 'and': return f'(evalExtI_andE_err {_bc_err_i(x["lhs"], venv)} {_bc_err_i(x["rhs"], venv)})'
                    if k == 'binop' and x['op'] == 'or': return f'(evalExtI_orE_err {_bc_err_i(x["lhs"], venv)} {_bc_err_i(x["rhs"], venv)})'
                    if k == 'binop' and x['op'] in ('eq', 'ne', 'lt', 'le', 'gt', 'ge'):
                        _proj = {'eq': '.1', 'ne': '.2.1', 'lt': '.2.2.1', 'le': '.2.2.2.1', 'gt': '.2.2.2.2.1', 'ge': '.2.2.2.2.2'}[x['op']]
                        return f'((evalExtI_cmp_err {_bc_err_i(x["lhs"], venv)} {_bc_err_i(x["rhs"], venv)}){_proj})'
                    if k == 'ite': return f'(evalExtI_iteE_err {_bc_err_i(x["cond"], venv)} {_bc_err_i(x["then"], venv)} {_bc_err_i(x["else"], venv)})'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        return _bc_err_i(h['expr'], sub_v)
                    raise ValueError(f'Unsupported bc_err_i: {x}')

                def _bc_err_b(x: dict[str, Any], venv: dict[str, tuple[str, Any]]) -> str:
                    k = x['kind']
                    if k == 'bytes_empty': return '(evalExtB_lit_err ([] : Bytes))'
                    if k == 'lit_bytes': return f'(evalExtB_lit_err {_lbytes(byte_lits_m[x["name"]][:int(x["len"])])})'
                    if k == 'bvar': return f'(evalExtB_bvar_err {int(x["slot"])})'
                    if k == 'ev_bytes': return f'(evalExtB_evBytes_err {int(x["slot"])})'
                    if k == 'var':
                        kv, rv = venv[x['name']]
                        if rv[0] == 'loc': return f'(evalExtB_locBytes_err {rv[1]})'
                        return _bc_err_b(rv[1], rv[2])
                    if k == 'rt_slice': return f'(evalExtB_rtSlice_err _hbc_ne {_bc_err_b(x["arg"], venv)} {_bc_err_i(x["offset"], venv)} {_bc_err_i(x["count"], venv)})'
                    if k == 'ite': return f'(evalExtB_iteB_err {_bc_err_i(x["cond"], venv)} {_bc_err_b(x["then"], venv)} {_bc_err_b(x["else"], venv)})'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        return _bc_err_b(h['expr'], sub_v)
                    raise ValueError(f'Unsupported bc_err_b: {x}')

                def _emit_bc_err_tail(idx_from: int, t_lines: list[str], t_ind: str, rc_hyp: str | None) -> None:
                    if rc_hyp:
                        t_lines.append(f'{t_ind}rw [← {rc_hyp}]')
                        t_lines.append(f'{t_ind}simp only [cModule_{tag}, List.getD, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]')
                    t_lines.append(f'{t_ind}have _hbc_ne : FSA_ERR_BYTE_CAP ≠ FSA_OK := by decide')
                    for kj in range(idx_from, len(acts_ast)):
                        sj = acts_ast[kj]
                        sjk = sj['kind']
                        if sjk == 'assign_svar':
                            t_lines.append(f'{t_ind}refine evalExtStmts_assignSVar_err_ex {_bc_err_i(sj["value"], {})} (fun _ => ?_)')
                        elif sjk == 'assign_bvar':
                            t_lines.append(f'{t_ind}refine evalExtStmts_assignBVar_err_ex _hbc_ne {_bc_err_b(sj["value"], {})} (fun _ => ?_)')
                        elif sjk == 'if_append_bvar':
                            t_lines.append(f'{t_ind}refine evalExtStmts_ifAppendBVar_err_ex _hbc_ne {_bc_err_i(sj["cond"], {})} {_bc_err_b(sj["value"], {})} ?_')
                        elif sjk == 'emit_block':
                            for loc_e in sj.get('locals', []):
                                is_be = 'fsa_slice_t' in loc_e['c_type'] or _tmp_low._is_bytes_expr(loc_e['expr'], {})
                                if is_be:
                                    t_lines.append(f'{t_ind}refine evalExtStmts_letBytes_err_ex {_bc_err_b(loc_e["expr"], {})} (fun _ => ?_)')
                                else:
                                    t_lines.append(f'{t_ind}refine evalExtStmts_letInt_err_ex {_bc_err_i(loc_e["expr"], {})} (fun _ => ?_)')
                            t_lines.append(f'{t_ind}refine evalExtStmts_pushEmit_err_ex _hbc_ne ?_')
                        else:
                            raise ValueError(f'Unsupported bc_err_tail stmt: {sjk}')
                    t_lines.append(f'{t_ind}exact evalExtStmts_nil_ex rfl')

                def _emit_ls_step_range(k_start: int, k_end: int, target_lines: list[str], s_ind: str, rc_hyp: str | None = None) -> None:
                    nonlocal cur_rhyps, cur_bhyps, cur_beq_hyps
                    for k_st in range(k_start, k_end):
                        st_c = acts_ast[k_st]
                        _ir_rws_all = _ir_rws_for(k_st)
                        sk = st_c['kind']
                        if sk == 'assign_svar':
                            sl = int(st_c['slot'])
                            gi = svar_ir_slots[sl]
                            vt = var_types[gi]
                            ex = st_c['value']
                            eh = _ls_extra_hyps()
                            target_lines.extend(_ls_unpack_str(s_ind))
                            if vt == 'int':
                                target_lines.append(f'{s_ind}refine {_ls_pfx}assign_svar_step (c := c) {_ls_i(ex, {}, cur_sr, [], eh)} (by simp only [{_ir_rws_all}, {val_eq_rws}]; (try simp only [hargs]); (try simp only [ite_one_zero_beq_zero, ite_one_zero_bne_zero, ite_one_zero_eq_zero, ite_one_zero_ne_zero, ite_zero_one_eq_zero, ite_cond_one_zero_eq_zero, decide_true_eq_prop, decide_false_eq_not, bne_iff_ne, ne_eq, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, Int.add_assoc, ↓reduceIte]); (try (first | rfl | omega | (repeat (any_goals (first | rfl | omega | exact Iff.rfl | exact decide_eq_true_iff | exact decide_eq_false_iff_not | apply ite_eq_int_congr | apply ite_bytes_congr | apply list_append_congr | apply list_cons_congr | apply int_beq_congr | apply and_congr | apply or_congr | apply not_congr))))); all_goals (try (first | rfl | omega | exact Iff.rfl | exact decide_eq_true_iff | exact decide_eq_false_iff_not | (simp only [ite_one_zero_beq_zero, ite_one_zero_bne_zero, ite_one_zero_eq_zero, ite_one_zero_ne_zero, ite_zero_one_eq_zero, ite_cond_one_zero_eq_zero, decide_true_eq_prop, decide_false_eq_not, bne_iff_ne, ne_eq, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, Int.add_assoc, ↓reduceIte]; first | rfl | omega | exact Iff.rfl)))) (rel_set_svar_{sl} c s _ hrel {_ls_i64_pf(ex, cur_sr, [], eh)}) ?_')
                            elif vt == 'bool':
                                target_lines.append(f'{s_ind}refine {_ls_pfx}assign_svar_step (c := c) {_ls_i(ex, {}, cur_sr, [], eh)} rfl (rel_set_svar_{sl} c s _ _ hrel (by simp only [{_ir_rws_all}, {val_eq_rws}]; (try simp only [hargs]); try (first | rfl | (simp; omega) | (split <;> rfl)))) ?_')
                            else:
                                target_lines.append(f'{s_ind}refine {_ls_pfx}assign_svar_step (c := c) {_ls_i(ex, {}, cur_sr, [], eh)} rfl (rel_set_svar_{sl} c s _ _ hrel (by omega)) ?_')
                            target_lines.append(f'{s_ind}clear ' + ' '.join([f'hsv_{ci}' for ci in range(num_svars)] + [f'hbv_{ci}' for ci in range(num_bvars)]))
                            new_rng = _calc_int_rng(ex, cur_sr, {})
                            new_rname = f'_lhr_{k_st+1}_{sl}' if new_rng else None
                            target_lines.append(f'{s_ind}intro _c\' _s\' _hrel\' _hnow\' _hst\' _hnm\' _hsv_eq _hos _hob _hoa _hod')
                            next_rhyps: dict[int, str] = {}
                            for ci_r, old_rn in cur_rhyps.items():
                                if ci_r == sl: continue
                                nr = f'_lhr_{k_st+1}_{ci_r}'
                                lo_r, hi_r = cur_sr[ci_r]
                                target_lines.append(f'{s_ind}have {nr} : {lo_r} ≤ _c\'.svars {ci_r} ∧ _c\'.svars {ci_r} ≤ {hi_r} := by rw [_hos {ci_r} (by decide)]; exact {old_rn}')
                                next_rhyps[ci_r] = nr
                            if new_rng and new_rname:
                                lo_n, hi_n = new_rng
                                target_lines.append(f'{s_ind}have {new_rname} : {lo_n} ≤ _c\'.svars {sl} ∧ _c\'.svars {sl} ≤ {hi_n} := by')
                                target_lines.extend(_ls_unpack_str(s_ind + '  '))
                                target_lines.append(f'{s_ind}  rw [_hsv_eq]')
                                target_lines.append(f'{s_ind}  (try simp only [argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, fsaMin_eq_min, int_min_def, Int.ofNat_eq_natCast, Int.reduceAdd, Int.reduceSub, Int.reduceMul])')
                                target_lines.append(f'{s_ind}  {_byteat_facts(ex, {})}(try first | trivial | exact ⟨by omega, by omega⟩ | (constructor <;> (first | trivial | omega | (split <;> (first | omega | (split <;> omega))))))')
                                cur_sr[sl] = new_rng
                                next_rhyps[sl] = new_rname
                            elif sl in cur_sr:
                                del cur_sr[sl]
                            next_bhyps: dict[int, str] = {}
                            for ci_b, old_bn in cur_bhyps.items():
                                nb = f'_lhbl_{k_st+1}_{ci_b}'
                                target_lines.append(f'{s_ind}have {nb} : (_c\'.bvars {ci_b}).length ≤ {cur_bl[ci_b]} := by rw [_hob {ci_b}]; exact {old_bn}')
                                next_bhyps[ci_b] = nb
                            next_beq_hyps: dict[int, str] = {}
                            for ci_b, old_bn in cur_beq_hyps.items():
                                nb = f'_lhbeq_{k_st+1}_{ci_b}'
                                target_lines.append(f'{s_ind}have {nb} : (_c\'.bvars {ci_b}).length = {cur_beq[ci_b]} := by rw [_hob {ci_b}]; exact {old_bn}')
                                next_beq_hyps[ci_b] = nb
                            target_lines.append(f'{s_ind}have _h_now\' : _s\'.now = nowMs := _hnow\'.trans _h_now')
                            old_clear = ['_hnow\'', 'c', 's', 'hrel', '_h_now', '_hst\'', '_hnm\'', '_hsv_eq', '_hos', '_hob', '_hoa', '_hod'] + list(cur_rhyps.values()) + list(cur_bhyps.values()) + list(cur_beq_hyps.values())
                            target_lines.append(f'{s_ind}clear ' + ' '.join(old_clear))
                            _rv_in = ['_c\'', '_s\'', '_hrel\''] + list(next_rhyps.values()) + list(next_bhyps.values()) + list(next_beq_hyps.values()) + ['_h_now\'']
                            _rv_out = ['c', 's', 'hrel'] + list(next_rhyps.values()) + list(next_bhyps.values()) + list(next_beq_hyps.values()) + ['_h_now']
                            target_lines.append(f'{s_ind}revert {" ".join(_rv_in)}; intro {" ".join(_rv_out)}')
                            cur_rhyps = next_rhyps
                            cur_bhyps = next_bhyps
                            cur_beq_hyps = next_beq_hyps
                        elif sk == 'assign_bvar':
                            sl = int(st_c['slot'])
                            ex = st_c['value']
                            eh = _ls_extra_hyps()
                            target_lines.extend(_ls_unpack_str(s_ind))
                            target_lines.append(f'{s_ind}refine {_ls_pfx}assign_bvar_step (c := c) {_ls_b(ex, {}, cur_sr, [], eh)} {_ls_cap_pf(ex, {}, eh)} (by simp only [{_ir_rws_all}, {val_eq_rws}]; (try simp only [hargs]); (try simp only [ite_one_zero_beq_zero, ite_one_zero_bne_zero, ite_one_zero_eq_zero, ite_one_zero_ne_zero, ite_zero_one_eq_zero, ite_cond_one_zero_eq_zero, decide_true_eq_prop, decide_false_eq_not, bne_iff_ne, ne_eq, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, Int.add_assoc, ↓reduceIte]); (try (first | rfl | omega | (repeat (any_goals (first | rfl | omega | exact Iff.rfl | exact decide_eq_true_iff | exact decide_eq_false_iff_not | apply ite_bytes_congr | apply list_append_congr | apply list_cons_congr | apply int_beq_congr | apply and_congr | apply or_congr | apply not_congr))))); all_goals (try (first | rfl | omega | exact Iff.rfl | exact decide_eq_true_iff | exact decide_eq_false_iff_not | (simp only [ite_one_zero_beq_zero, ite_one_zero_bne_zero, ite_one_zero_eq_zero, ite_one_zero_ne_zero, ite_zero_one_eq_zero, ite_cond_one_zero_eq_zero, decide_true_eq_prop, decide_false_eq_not, bne_iff_ne, ne_eq, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, Int.add_assoc, ↓reduceIte]; first | rfl | omega | exact Iff.rfl)))) (rel_set_bvar_{sl} c s _ hrel {_ls_cap_pf(ex, {}, eh)}) ?_')
                            target_lines.append(f'{s_ind}clear ' + ' '.join([f'hsv_{ci}' for ci in range(num_svars)] + [f'hbv_{ci}' for ci in range(num_bvars)]))
                            target_lines.append(f'{s_ind}intro _c\' _s\' _hrel\' _hnow\' _hst\' _hnm\' _hos _hob _hbl _hoa _hod')
                            next_rhyps = {}
                            for ci_r, old_rn in cur_rhyps.items():
                                nr = f'_lhr_{k_st+1}_{ci_r}'
                                lo_r, hi_r = cur_sr[ci_r]
                                target_lines.append(f'{s_ind}have {nr} : {lo_r} ≤ _c\'.svars {ci_r} ∧ _c\'.svars {ci_r} ≤ {hi_r} := by rw [_hos {ci_r}]; exact {old_rn}')
                                next_rhyps[ci_r] = nr
                            next_bhyps = {}
                            for ci_b, old_bn in cur_bhyps.items():
                                if ci_b == sl: continue
                                nb = f'_lhbl_{k_st+1}_{ci_b}'
                                target_lines.append(f'{s_ind}have {nb} : (_c\'.bvars {ci_b}).length ≤ {cur_bl[ci_b]} := by rw [_hob {ci_b} (by decide)]; exact {old_bn}')
                                next_bhyps[ci_b] = nb
                            if sl in cur_bl and sl not in next_bhyps:
                                del cur_bl[sl]
                            def _calc_beq(node: dict[str, Any]) -> int | None:
                                nk = node.get('kind')
                                if nk == 'bvar':
                                    return cur_beq.get(int(node['slot']))
                                if nk == 'lit_bytes':
                                    return int(node['len'])
                                if nk == 'bytes_empty':
                                    return 0
                                if nk in ('pack8', 'pack16', 'pack32'):
                                    return {'pack8': 1, 'pack16': 2, 'pack32': 4}[nk]
                                if nk == 'rt_slice' and node['count'].get('kind') == 'int':
                                    return int(node['count']['value'])
                                if nk == 'ite':
                                    lt = _calc_beq(node['then']); lf = _calc_beq(node['else'])
                                    return lt if (lt is not None and lt == lf) else None
                                return None
                            _new_beq_sl = _calc_beq(ex) if sl in cur_beq else None
                            _old_beq_sl_bn = cur_beq_hyps.get(sl)
                            next_beq_hyps = {}
                            for ci_b, old_bn in cur_beq_hyps.items():
                                if ci_b == sl: continue
                                nb = f'_lhbeq_{k_st+1}_{ci_b}'
                                target_lines.append(f'{s_ind}have {nb} : (_c\'.bvars {ci_b}).length = {cur_beq[ci_b]} := by rw [_hob {ci_b} (by decide)]; exact {old_bn}')
                                next_beq_hyps[ci_b] = nb
                            if _new_beq_sl is not None and _old_beq_sl_bn is not None and _new_beq_sl == cur_beq[sl]:
                                nb_sl = f'_lhbeq_{k_st+1}_{sl}'
                                target_lines.append(f'{s_ind}have {nb_sl} : (_c\'.bvars {sl}).length = {_new_beq_sl} := by')
                                target_lines.append(f'{s_ind}  rw [_hbl]; (try simp only [{val_eq_rws}, fsaPack8_len, fsaPack16_len, fsaPack32_len, valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, apply_ite List.length, byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast])')
                                target_lines.append(f'{s_ind}  (try simp only [hargs])')
                                target_lines.append(f'{s_ind}  (try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, ne_eq, Int.add_assoc, ite_one_zero_eq_zero, ite_one_zero_ne_zero, ite_zero_one_eq_zero])')
                                target_lines.append(f'{s_ind}  repeat (first | exact {_old_beq_sl_bn} | omega | (split <;> (first | exact {_old_beq_sl_bn} | omega | ((try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, ne_eq, Int.add_assoc] at *); omega))))')
                                next_beq_hyps[sl] = nb_sl
                            elif sl in cur_beq and sl not in next_beq_hyps:
                                del cur_beq[sl]
                            target_lines.append(f'{s_ind}have _h_now\' : _s\'.now = nowMs := _hnow\'.trans _h_now')
                            old_clear = ['_hnow\'', 'c', 's', 'hrel', '_h_now', '_hst\'', '_hnm\'', '_hos', '_hob', '_hbl', '_hoa', '_hod'] + list(cur_rhyps.values()) + list(cur_bhyps.values()) + list(cur_beq_hyps.values())
                            target_lines.append(f'{s_ind}clear ' + ' '.join(old_clear))
                            _rv_in = ['_c\'', '_s\'', '_hrel\''] + list(next_rhyps.values()) + list(next_bhyps.values()) + list(next_beq_hyps.values()) + ['_h_now\'']
                            _rv_out = ['c', 's', 'hrel'] + list(next_rhyps.values()) + list(next_bhyps.values()) + list(next_beq_hyps.values()) + ['_h_now']
                            target_lines.append(f'{s_ind}revert {" ".join(_rv_in)}; intro {" ".join(_rv_out)}')
                            cur_rhyps = next_rhyps
                            cur_bhyps = next_bhyps
                            cur_beq_hyps = next_beq_hyps
                        elif sk == 'if_append_bvar':
                            sl = int(st_c['slot'])
                            cond_ex = st_c['cond']
                            ex = st_c['value']
                            mlen = int(st_c['max_len'])
                            eh = _ls_extra_hyps()
                            target_lines.extend(_ls_unpack_str(s_ind))
                            _cap_simp = f'cModule_{tag}, List.getD, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.length_append, List.length_drop, byteSlice, argsToEnv, List.length_take'
                            target_lines.append(f'{s_ind}refine ls_bc_if_append_bvar_step (c := c) {_ls_p(cond_ex, {}, cur_sr, [], eh)} (fun _ => {_ls_b(ex, {}, cur_sr, [], eh)}) (by intro _; simp only [{_cap_simp}]; omega) (by simpa [{_cap_simp}] using hbv_{sl}.2) (by simp only [{_ir_rws_all}, {val_eq_rws}]; (try simp only [hargs]); (try simp only [ite_one_zero_beq_zero, ite_one_zero_bne_zero, ite_one_zero_eq_zero, ite_one_zero_ne_zero, ite_zero_one_eq_zero, ite_cond_one_zero_eq_zero, decide_true_eq_prop, decide_false_eq_not, bne_iff_ne, ne_eq, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, Int.add_assoc, ↓reduceIte]); (try (first | rfl | omega | (repeat (any_goals (first | rfl | omega | exact Iff.rfl | exact decide_eq_true_iff | exact decide_eq_false_iff_not | apply ite_bytes_congr | apply list_append_congr | apply list_cons_congr | apply int_beq_congr | apply and_congr | apply or_congr | apply not_congr | (congr 1)))))); all_goals (try (first | rfl | omega | exact Iff.rfl | exact decide_eq_true_iff | exact decide_eq_false_iff_not | (simp only [ite_one_zero_beq_zero, ite_one_zero_bne_zero, ite_one_zero_eq_zero, ite_one_zero_ne_zero, ite_zero_one_eq_zero, ite_cond_one_zero_eq_zero, decide_true_eq_prop, decide_false_eq_not, bne_iff_ne, ne_eq, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, Int.add_assoc, ↓reduceIte]; first | rfl | omega | exact Iff.rfl)))) (rel_set_bvar_{sl} c s _ hrel (by split <;> (first | exact hbv_{sl}.2 | (simp only [List.length_take]; omega))))')
                            target_lines.append(f'{s_ind}  (by')
                            target_lines.append(f'{s_ind}    intro _ _')
                            _emit_bc_err_tail(k_st + 1, target_lines, s_ind + '    ', rc_hyp)
                            target_lines.append(f'{s_ind}  ) ?_')
                            target_lines.append(f'{s_ind}clear ' + ' '.join([f'hsv_{ci}' for ci in range(num_svars)] + [f'hbv_{ci}' for ci in range(num_bvars)]))
                            target_lines.append(f'{s_ind}intro _c\' _s\' _hrel\' _hnow\' _hst\' _hnm\' _hos _hob _hbl _hoa _hod')
                            next_rhyps = {}
                            for ci_r, old_rn in cur_rhyps.items():
                                nr = f'_lhr_{k_st+1}_{ci_r}'
                                lo_r, hi_r = cur_sr[ci_r]
                                target_lines.append(f'{s_ind}have {nr} : {lo_r} ≤ _c\'.svars {ci_r} ∧ _c\'.svars {ci_r} ≤ {hi_r} := by rw [_hos {ci_r}]; exact {old_rn}')
                                next_rhyps[ci_r] = nr
                            next_bhyps = {}
                            for ci_b, old_bn in cur_bhyps.items():
                                if ci_b == sl: continue
                                nb = f'_lhbl_{k_st+1}_{ci_b}'
                                target_lines.append(f'{s_ind}have {nb} : (_c\'.bvars {ci_b}).length ≤ {cur_bl[ci_b]} := by rw [_hob {ci_b} (by decide)]; exact {old_bn}')
                                next_bhyps[ci_b] = nb
                            if sl in cur_bl and sl not in next_bhyps:
                                del cur_bl[sl]
                            next_beq_hyps = {}
                            for ci_b, old_bn in cur_beq_hyps.items():
                                if ci_b == sl: continue
                                nb = f'_lhbeq_{k_st+1}_{ci_b}'
                                target_lines.append(f'{s_ind}have {nb} : (_c\'.bvars {ci_b}).length = {cur_beq[ci_b]} := by rw [_hob {ci_b} (by decide)]; exact {old_bn}')
                                next_beq_hyps[ci_b] = nb
                            if sl in cur_beq and sl not in next_beq_hyps:
                                del cur_beq[sl]
                            target_lines.append(f'{s_ind}have _h_now\' : _s\'.now = nowMs := _hnow\'.trans _h_now')
                            old_clear = ['_hnow\'', 'c', 's', 'hrel', '_h_now', '_hst\'', '_hnm\'', '_hos', '_hob', '_hbl', '_hoa', '_hod'] + list(cur_rhyps.values()) + list(cur_bhyps.values()) + list(cur_beq_hyps.values())
                            target_lines.append(f'{s_ind}clear ' + ' '.join(old_clear))
                            _rv_in = ['_c\'', '_s\'', '_hrel\''] + list(next_rhyps.values()) + list(next_bhyps.values()) + list(next_beq_hyps.values()) + ['_h_now\'']
                            _rv_out = ['c', 's', 'hrel'] + list(next_rhyps.values()) + list(next_bhyps.values()) + list(next_beq_hyps.values()) + ['_h_now']
                            target_lines.append(f'{s_ind}revert {" ".join(_rv_in)}; intro {" ".join(_rv_out)}')
                            cur_rhyps = next_rhyps
                            cur_bhyps = next_bhyps
                            cur_beq_hyps = next_beq_hyps
                        elif sk == 'emit_block':
                            blk_env: dict[str, tuple[str, Any]] = {}
                            eh = _ls_extra_hyps()
                            cur_b_locs: list[tuple[int, str]] = []
                            cur_i_locs: list[tuple[int, str]] = []
                            ev_loc_hyps: list[str] = []
                            _blk_clear_hyps: list[str] = []
                            target_lines.extend(_ls_unpack_str(s_ind))
                            for loc in st_c['locals']:
                                _cur_loc_hyps = [h for _, h in cur_b_locs] + [h for _, h in cur_i_locs] + ev_loc_hyps
                                is_b = 'fsa_slice_t' in loc['c_type'] or _tmp_low._is_bytes_expr(loc['expr'], {k: (v[0], '') for k, v in blk_env.items()})
                                if is_b:
                                    lid = _loc_counter[1]; _loc_counter[1] += 1
                                    target_lines.append(f'{s_ind}refine {_ls_pfx}let_bytes_step (cfg := cfg_{tag}) (cm := cModule_{tag}) (c := c) {_ls_b(loc["expr"], blk_env, cur_sr, [], eh + _cur_loc_hyps)} ?_')
                                    lh = f'_lloc_b_{lid}'
                                    target_lines.append(f'{s_ind}intro _env_b_{lid} {lh} _hevi_{lid} _hevb_{lid} _hli_{lid} _hlb_{lid}')
                                    _blk_clear_hyps.extend([lh, f'_hevi_{lid}', f'_hevb_{lid}', f'_hli_{lid}', f'_hlb_{lid}'])
                                    _next_b: list[tuple[int, str]] = []
                                    for _plid, _ph in cur_b_locs:
                                        _nh = f'_lbc_{lid}_{_plid}'
                                        target_lines.append(f'{s_ind}have {_nh} := (_hlb_{lid} {_plid} (by decide)).trans {_ph}')
                                        _blk_clear_hyps.append(_nh)
                                        _next_b.append((_plid, _nh))
                                    _next_b.append((lid, lh))
                                    _next_i: list[tuple[int, str]] = []
                                    for _plid, _ph in cur_i_locs:
                                        _nh = f'_lic_{lid}_{_plid}'
                                        target_lines.append(f'{s_ind}have {_nh} := (congrFun _hli_{lid} {_plid}).trans {_ph}')
                                        _blk_clear_hyps.append(_nh)
                                        _next_i.append((_plid, _nh))
                                    cur_b_locs = _next_b
                                    cur_i_locs = _next_i
                                    ev_loc_hyps.extend([f'_hevi_{lid}', f'_hevb_{lid}'])
                                    blk_env[loc['name']] = ('b', ('loc', lid))
                                else:
                                    lid = _loc_counter[0]; _loc_counter[0] += 1
                                    target_lines.append(f'{s_ind}refine {_ls_pfx}let_int_step (cfg := cfg_{tag}) (cm := cModule_{tag}) (c := c) {_ls_i(loc["expr"], blk_env, cur_sr, [], eh + _cur_loc_hyps)} ?_')
                                    lh = f'_lloc_i_{lid}'
                                    target_lines.append(f'{s_ind}intro _env_i_{lid} {lh} _hevi_i_{lid} _hevb_i_{lid} _hli_i_{lid} _hlb_i_{lid}')
                                    _blk_clear_hyps.extend([lh, f'_hevi_i_{lid}', f'_hevb_i_{lid}', f'_hli_i_{lid}', f'_hlb_i_{lid}'])
                                    _next_i = []
                                    for _plid, _ph in cur_i_locs:
                                        _nh = f'_lii_{lid}_{_plid}'
                                        target_lines.append(f'{s_ind}have {_nh} := (_hli_i_{lid} {_plid} (by decide)).trans {_ph}')
                                        _blk_clear_hyps.append(_nh)
                                        _next_i.append((_plid, _nh))
                                    _next_i.append((lid, lh))
                                    _next_b = []
                                    for _plid, _ph in cur_b_locs:
                                        _nh = f'_lbi_{lid}_{_plid}'
                                        target_lines.append(f'{s_ind}have {_nh} := (congrFun _hlb_i_{lid} {_plid}).trans {_ph}')
                                        _blk_clear_hyps.append(_nh)
                                        _next_b.append((_plid, _nh))
                                    cur_i_locs = _next_i
                                    cur_b_locs = _next_b
                                    ev_loc_hyps.extend([f'_hevi_i_{lid}', f'_hevb_i_{lid}'])
                                    blk_env[loc['name']] = ('i', ('loc', lid))
                            loc_hyps = [h for _, h in cur_b_locs] + [h for _, h in cur_i_locs] + ev_loc_hyps
                            call = st_c['call']
                            pm = push_msgs_m[call['callee']]
                            ft = 'evalExtFields_nil'
                            for fspec in reversed(pm['fields']):
                                aex = call['args'][fspec['slot']]
                                if fspec['ctor'] == 'fsa_rt_pe_bytes':
                                    ft = f'(evalExtFields_cons_b {_ls_b(aex, blk_env, cur_sr, [], eh + loc_hyps)} {ft})'
                                else:
                                    ft = f'(evalExtFields_cons_i {_ls_i(aex, blk_env, cur_sr, [], eh + loc_hyps)} {ft})'
                            _max_ef = max((len(mv.get('fields', {})) for mv in model.get('messages', {}).values()), default=1)
                            _ef_disj = ' ∨ '.join(f'idx = {k}' for k in range(_max_ef))
                            _ef_rcases = ' | '.join('rfl' for _ in range(_max_ef))
                            target_lines.append(f'{s_ind}refine {_ls_pfx}emit_step {ft} (by refine ⟨rfl, rfl, fun idx hidx => ?_⟩; dsimp only at hidx ⊢; simp only [List.length_cons, List.length_nil] at hidx; have _h_ef : {_ef_disj} := (by omega); rcases _h_ef with {_ef_rcases}; all_goals (simp only [{_ir_rws_all}, {val_eq_rws}, fieldMatchesIR, List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons, List.map_nil{", " + ", ".join(loc_hyps) if loc_hyps else ""}]; (try simp only [hargs]); try (first | rfl | omega))) _h_em ?_')
                            target_lines.append(f'{s_ind}intro _em\' _iem\' _h_em\'; clear _h_em em iem; revert _em\' _iem\' _h_em\'; intro em iem _h_em')
                            _clr_emit = [f'hsv_{ci}' for ci in range(num_svars)] + [f'hbv_{ci}' for ci in range(num_bvars)] + list(reversed(_blk_clear_hyps))
                            target_lines.append(f'{s_ind}clear ' + ' '.join(_clr_emit))
                        elif sk == 'cancel_timer':
                            ti_a = int(st_c['timer'])
                            target_lines.append(f'{s_ind}refine ls_cancel_timer_step (rel_cancel_timer c s {ti_a} hrel (by decide)) ?_')
                            target_lines.append(f'{s_ind}intro _c\' _s\' _hrel\' _hnow\' _hst\' _hnm\' _hos _hob')
                            next_rhyps = {}
                            for ci_r, old_rn in cur_rhyps.items():
                                nr = f'_lhr_{k_st+1}_{ci_r}'
                                lo_r, hi_r = cur_sr[ci_r]
                                target_lines.append(f'{s_ind}have {nr} : {lo_r} ≤ _c\'.svars {ci_r} ∧ _c\'.svars {ci_r} ≤ {hi_r} := by rw [_hos {ci_r}]; exact {old_rn}')
                                next_rhyps[ci_r] = nr
                            next_bhyps = {}
                            for ci_b, old_bn in cur_bhyps.items():
                                nb = f'_lhbl_{k_st+1}_{ci_b}'
                                target_lines.append(f'{s_ind}have {nb} : (_c\'.bvars {ci_b}).length ≤ {cur_bl[ci_b]} := by rw [_hob {ci_b}]; exact {old_bn}')
                                next_bhyps[ci_b] = nb
                            next_beq_hyps = {}
                            for ci_b, old_bn in cur_beq_hyps.items():
                                nb = f'_lhbeq_{k_st+1}_{ci_b}'
                                target_lines.append(f'{s_ind}have {nb} : (_c\'.bvars {ci_b}).length = {cur_beq[ci_b]} := by rw [_hob {ci_b}]; exact {old_bn}')
                                next_beq_hyps[ci_b] = nb
                            target_lines.append(f'{s_ind}have _h_now\' : _s\'.now = nowMs := _hnow\'.trans _h_now')
                            old_clear = ['_hnow\'', 'c', 's', 'hrel', '_h_now', '_hst\'', '_hnm\'', '_hos', '_hob'] + list(cur_rhyps.values()) + list(cur_bhyps.values()) + list(cur_beq_hyps.values())
                            target_lines.append(f'{s_ind}clear ' + ' '.join(old_clear))
                            _rv_in = ['_c\'', '_s\'', '_hrel\''] + list(next_rhyps.values()) + list(next_bhyps.values()) + list(next_beq_hyps.values()) + ['_h_now\'']
                            _rv_out = ['c', 's', 'hrel'] + list(next_rhyps.values()) + list(next_bhyps.values()) + list(next_beq_hyps.values()) + ['_h_now']
                            target_lines.append(f'{s_ind}revert {" ".join(_rv_in)}; intro {" ".join(_rv_out)}')
                            cur_rhyps = next_rhyps
                            cur_bhyps = next_bhyps
                            cur_beq_hyps = next_beq_hyps

                def _c_stmt_count(st_node: dict[str, Any]) -> int:
                    if st_node['kind'] == 'emit_block':
                        return len(st_node.get('locals', [])) + 1
                    return 1

                if not _use_chunks:
                    _hem_line = f'{w_ind}have _h_em : emitsMatchIR ([] : List CEmit) ([] : List TypedMachine.Message) := emitsMatchIR_nil'
                    _hem_idx = len(lines) - 1 - lines[::-1].index(_hem_line)
                    lines.insert(_hem_idx, f'{w_ind}simp only [cModule_{tag}, Approved.rule_{ri}, withoutFiring, List.getD, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]')
                    _emit_ls_step_range(0, len(acts_ast), lines, w_ind)
                else:
                    lines.append(f'{w_ind}simp only [withoutFiring]')
                    lines.append(f'{w_ind}rw [show (cModule_{tag}.actions.getD {aidx} []) = (cModule_{tag}.actions.getD {aidx} []).drop 0 from rfl]')
                    lines.append(f'{w_ind}rw [show Approved.rule_{ri}.actions = Approved.rule_{ri}.actions.drop 0 from rfl]')
                    _c_pos = 0
                    for _ci_chk, _start_k in enumerate(range(0, len(acts_ast), _LS_CHUNK)):
                        _end_k = min(len(acts_ast), _start_k + _LS_CHUNK)
                        _c_start = _c_pos
                        _c_len = sum(_c_stmt_count(acts_ast[_idx]) for _idx in range(_start_k, _end_k))
                        _c_end = _c_start + _c_len
                        _c_pos = _c_end
                        _in_r = [(ci, cur_sr[ci][0], cur_sr[ci][1], cur_rhyps[ci]) for ci in sorted(cur_rhyps)]
                        _in_b = [(bi, cur_bl[bi], cur_bhyps[bi]) for bi in sorted(cur_bhyps)]
                        _in_beq = [(bi, cur_beq[bi], cur_beq_hyps[bi]) for bi in sorted(cur_beq_hyps)]
                        _in_r_names = [rn for _, _, _, rn in _in_r]
                        _in_b_names = [bn for _, _, bn in _in_b]
                        _in_beq_names = [bn for _, _, bn in _in_beq]
                        _chk_body: list[str] = []
                        _emit_ls_step_range(_start_k, _end_k, _chk_body, '  ', rc_hyp=f'_hrc_{_ci_chk}')
                        _out_r = [(ci, cur_sr[ci][0], cur_sr[ci][1], cur_rhyps[ci]) for ci in sorted(cur_rhyps)]
                        _out_b = [(bi, cur_bl[bi], cur_bhyps[bi]) for bi in sorted(cur_bhyps)]
                        _out_beq = [(bi, cur_beq[bi], cur_beq_hyps[bi]) for bi in sorted(cur_beq_hyps)]
                        _out_r_names = [rn for _, _, _, rn in _out_r]
                        _out_b_names = [bn for _, _, bn in _out_b]
                        _out_beq_names = [bn for _, _, bn in _out_beq]
                        _cname = f'ls_{tag}_r{ri}_chk_{_ci_chk}'
                        _chk_decl: list[str] = [
                            f'private theorem {_cname} (nowMs : Int)',
                        ]
                        if not is_tmr:
                            _chk_decl.append(f'    (fields : TypedIR.Values) ' + ' '.join(_ev_arg_decls))
                            if _ev_arg_lits:
                                _chk_decl.append(f'    (hargs : argsMatchesIR {ei} [{", ".join(_ev_arg_lits)}] fields)')
                        for _nm_e, _prop_e in _ev_rt_bds:
                            _chk_decl.append(f'    ({_nm_e} : {_prop_e})')
                        _chk_decl.append(f'    (c : CExtMachine) (s : Snapshot) (em : List CEmit) (iem : List TypedMachine.Message)')
                        _chk_decl.append(f'    (hrel : ExtTimedStateRelM c s) (_h_em : emitsMatchIR em iem)')
                        for ci, lo, hi, rn in _in_r:
                            _chk_decl.append(f'    ({rn} : {lo} ≤ c.svars {ci} ∧ c.svars {ci} ≤ {hi})')
                        for bi, cap, bn in _in_b:
                            _chk_decl.append(f'    ({bn} : (c.bvars {bi}).length ≤ {cap})')
                        for bi, eq_n, bn in _in_beq:
                            _chk_decl.append(f'    ({bn} : (c.bvars {bi}).length = {eq_n})')
                        _chk_decl.append(f'    (_h_now : s.now = nowMs)')
                        _chk_decl.append(f'    (P : CExtMachine → List CEmit → Snapshot → List TypedMachine.Message → Prop)')
                        _hcont_preds = (
                            [f'{lo} ≤ c\'.svars {ci} ∧ c\'.svars {ci} ≤ {hi}' for ci, lo, hi, _ in _out_r]
                            + [f'(c\'.bvars {bi}).length ≤ {cap}' for bi, cap, _ in _out_b]
                            + [f'(c\'.bvars {bi}).length = {eq_n}' for bi, eq_n, _ in _out_beq]
                            + ['s\'.now = nowMs']
                        )
                        _chk_has_env_mut = any(acts_ast[_idx]['kind'] == 'emit_block' and acts_ast[_idx].get('locals') for _idx in range(_start_k, _end_k))
                        _chk_decl.append(
                            f'    (hcont : ∀ c\' s\' em\' iem\' {"env_out " if _chk_has_env_mut else ""}, ExtTimedStateRelM c\' s\' → emitsMatchIR em\' iem\' → '
                            + ' → '.join(_hcont_preds) + ' →'
                        )
                        _chk_env_out = 'env_out' if _chk_has_env_mut else env_expr_local
                        if has_bc_r:
                            _chk_decl.append(f'      ∃ cf emf e sf iemf,')
                            _chk_decl.append(f'        evalExtStmts cfg_{tag} cModule_{tag} c\' {_chk_env_out} em\' FSA_OK ((cModule_{tag}.actions.getD {aidx} []).drop {_c_end}) = some (cf, emf, e) ∧')
                            _chk_decl.append(f'        ((e = FSA_OK ∧ TypedMachine.work (Approved.rule_{ri}.actions.drop {_end_k}) s\' {fields_expr} iem\' = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP)) :')
                            _chk_decl.append(f'    ∃ cf emf e sf iemf,')
                            _chk_decl.append(f'      evalExtStmts cfg_{tag} cModule_{tag} c {env_expr_local} em FSA_OK ((cModule_{tag}.actions.getD {aidx} []).drop {_c_start}) = some (cf, emf, e) ∧')
                            _chk_decl.append(f'      ((e = FSA_OK ∧ TypedMachine.work (Approved.rule_{ri}.actions.drop {_start_k}) s {fields_expr} iem = .ok (sf, iemf) ∧ P cf emf sf iemf) ∨ e = FSA_ERR_BYTE_CAP) := by')
                        else:
                            _chk_decl.append(f'      ∃ cf emf sf iemf,')
                            _chk_decl.append(f'        evalExtStmts cfg_{tag} cModule_{tag} c\' {_chk_env_out} em\' FSA_OK ((cModule_{tag}.actions.getD {aidx} []).drop {_c_end}) = some (cf, emf, FSA_OK) ∧')
                            _chk_decl.append(f'        TypedMachine.work (Approved.rule_{ri}.actions.drop {_end_k}) s\' {fields_expr} iem\' = .ok (sf, iemf) ∧ P cf emf sf iemf) :')
                            _chk_decl.append(f'    ∃ cf emf sf iemf,')
                            _chk_decl.append(f'      evalExtStmts cfg_{tag} cModule_{tag} c {env_expr_local} em FSA_OK ((cModule_{tag}.actions.getD {aidx} []).drop {_c_start}) = some (cf, emf, FSA_OK) ∧')
                            _chk_decl.append(f'      TypedMachine.work (Approved.rule_{ri}.actions.drop {_start_k}) s {fields_expr} iem = .ok (sf, iemf) ∧ P cf emf sf iemf := by')
                        if not is_tmr and _ev_arg_lits:
                            _chk_decl.append(f'  try simp only [argsMatchesIR] at hargs')
                        _chk_decl.append(f'  rw [list_drop_take_drop (cModule_{tag}.actions.getD {aidx} []) {_c_start} {_c_len}]')
                        _chk_decl.append(f'  rw [list_drop_take_drop Approved.rule_{ri}.actions {_start_k} {_end_k - _start_k}]')
                        _chk_decl.append(f'  generalize _hrc_{_ci_chk} : (cModule_{tag}.actions.getD {aidx} []).drop {_c_end} = restC at hcont ⊢')
                        _chk_decl.append(f'  generalize _hri_{_ci_chk} : Approved.rule_{ri}.actions.drop {_end_k} = restIR at hcont ⊢')
                        _chk_decl.append(f'  simp only [cModule_{tag}, Approved.rule_{ri}, List.getD, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]')
                        _chk_decl.extend(_chk_body)
                        _chk_decl.append(f'  exact hcont c s em iem {"_ " if _chk_has_env_mut else ""}hrel _h_em ' + ' '.join(_out_r_names + _out_b_names + _out_beq_names + ['_h_now']))
                        _chk_decl.append('')
                        lines[_rule_insert_pos:_rule_insert_pos] = _chk_decl
                        _rule_insert_pos += len(_chk_decl)
                        # Call chunk from rule_{ri}_refines_{tag}
                        _c_args = ['nowMs']
                        if not is_tmr:
                            _c_args.append('fields')
                            _c_args.extend(_ev_arg_vals)
                            if _ev_arg_lits:
                                _c_args.append('(by simp only [argsMatchesIR]; exact hargs)')
                        _c_args.extend([_nm_e for _nm_e, _ in _ev_rt_bds])
                        _c_args.extend(['c', 's', 'em', 'iem', 'hrel', '_h_em', *_in_r_names, *_in_b_names, *_in_beq_names, '_h_now', '_'])
                        _next_intros = ' '.join(['c', 's', 'em', 'iem', *(['_env_out'] if _chk_has_env_mut else []), 'hrel', '_h_em', *_out_r_names, *_out_b_names, *_out_beq_names, '_h_now'])
                        lines.append(f'{w_ind}refine {_cname} {" ".join(_c_args)} (fun {_next_intros} => ?_)')
                    lines.append(f'{w_ind}simp only [cModule_{tag}, Approved.rule_{ri}, List.getD, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.drop_succ_cons, List.drop_zero]')

                # Base case (`[]`, `[]`)
                lines.append(f'{w_ind}refine {_ls_pfx}done ⟨⟨rfl, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2⟩, _h_em, _h_now, by')
                lines.extend(_ls_unpack_str(w_ind + '  '))
                _eh_f = (', ' + ', '.join(list(cur_rhyps.values()) + list(cur_bhyps.values()) + list(cur_beq_hyps.values()))) if (cur_rhyps or cur_bhyps or cur_beq_hyps) else ''
                _bl_defs = ' '.join(f'have _hfbl_{bi} : (s.values.buffers {bvar_ir_slots[bi]}).length ≤ {cur_bl[bi]} := hbv_{bi}.1 ▸ {bn};' for bi, bn in sorted(cur_bhyps.items()))
                _beq_defs = ' '.join(f'have _hfbeq_{bi} : (s.values.buffers {bvar_ir_slots[bi]}).length = {cur_beq[bi]} := hbv_{bi}.1 ▸ {bn};' for bi, bn in sorted(cur_beq_hyps.items()))
                _bc_defs = ' '.join(f'have _hfbc_{bi} : (s.values.buffers {bvar_ir_slots[bi]}).length ≤ {bvar_caps[bi]} := hbv_{bi}.1 ▸ hbv_{bi}.2;' for bi in range(num_bvars))
                if hinv_extract_ok:
                    lines.append(f'{w_ind}  apply facts_to_hinv')
                    _bdefs_line = f'{_bl_defs} {_beq_defs} {_bc_defs}'.strip()
                    if _bdefs_line:
                        lines.append(f'{w_ind}  {_bdefs_line}')
                    lines.append(f'{w_ind}  simp only [Value, {val_eq_rws}]')
                    lines.append(f'{w_ind}  repeat\' (apply And.intro)')
                    _all_b_alts = [f'exact _hfbl_{bi}' for bi in sorted(cur_bhyps)] + [f'exact _hfbeq_{bi}' for bi in sorted(cur_beq_hyps)] + [f'exact _hfbc_{ci}' for ci in range(num_bvars)] + [f'exact hbv_{ci}.2' for ci in range(num_bvars)]
                    lines.append(f'{w_ind}  all_goals (first | ' + ' | '.join(_all_b_alts) + ' | omega)')
                else:
                    _bdefs_line = f'{_bl_defs} {_beq_defs} {_bc_defs}'.strip()
                    if _bdefs_line:
                        lines.append(f'{w_ind}  {_bdefs_line}')
                    lines.append(f'{w_ind}  simp only [invariantsHold, Approved.model, {ri_inv_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context, TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, ge_iff_le, decide_eq_true_eq, {val_eq_rws}{_eh_f}]')
                    lines.append(f'{w_ind}  repeat\' (apply And.intro)')
                    _all_b_alts = [f'exact _hfbl_{bi}' for bi in sorted(cur_bhyps)] + [f'exact _hfbeq_{bi}' for bi in sorted(cur_beq_hyps)] + [f'exact _hfbc_{ci}' for ci in range(num_bvars)] + [f'exact hbv_{ci}.2' for ci in range(num_bvars)]
                    lines.append(f'{w_ind}  all_goals (first | ' + ' | '.join(_all_b_alts) + ' | omega)')
                lines.append(f'{w_ind}  ⟩')
                # Finish rule_{ri}_refines_{tag}
                if has_bc_r:
                    lines.append(f'{p_ind}rcases _hls_all with ⟨m1, em1, e1, snap0, em0, hst_eq, ⟨rfl, hwk, hrel_f, hem_f, hsn, hinv_post⟩ | rfl⟩')
                    lines.append(f'{p_ind}· have ht_ok := runRule_of_work_ok Approved.model {{ s with now := nowMs }} Approved.rule_{ri} {fields_expr} {ei} {firing_lean} _ _ hwk hinv_post')
                    if check_invs:
                        lines.append(f'{p_ind}  have hinv_f : evalExtInvs cfg_{tag} cModule_{tag}.byteCap {{ m1 with state := {to_st} }} emptyEnv FSA_OK cModule_{tag}.invariants = some (true, FSA_OK) := evalExtInvs_{tag}_of_ir _ _ hinv_post hrel_f')
                        lines.append(f'{p_ind}  exact Or.inl ⟨{{ m1 with state := {to_st} }}, em1, _, evalExtRunAction_ok_check_of_stmts rfl hst_eq rfl hinv_f, ht_ok, hrel_f, hem_f, hsn⟩')
                    else:
                        lines.append(f'{p_ind}  exact Or.inl ⟨{{ m1 with state := {to_st} }}, em1, _, evalExtRunAction_ok_of_stmts rfl hst_eq rfl, ht_ok, hrel_f, hem_f, hsn⟩')
                    if has_arm:
                        lines.append(f'{p_ind}· exact Or.inr (Or.inr ⟨m1, evalExtRunAction_err_of_stmts rfl hst_eq rfl (by decide)⟩)')
                    else:
                        lines.append(f'{p_ind}· exact Or.inr ⟨m1, evalExtRunAction_err_of_stmts rfl hst_eq rfl (by decide)⟩')
                else:
                    lines.append(f'{p_ind}rcases _hls_all with ⟨m1, em1, snap0, em0, hst_eq, hwk, hrel_f, hem_f, hsn, hinv_post⟩')
                    lines.append(f'{p_ind}have ht_ok := runRule_of_work_ok Approved.model {{ s with now := nowMs }} Approved.rule_{ri} {fields_expr} {ei} {firing_lean} _ _ hwk hinv_post')
                    if check_invs:
                        lines.append(f'{p_ind}have hinv_f : evalExtInvs cfg_{tag} cModule_{tag}.byteCap {{ m1 with state := {to_st} }} emptyEnv FSA_OK cModule_{tag}.invariants = some (true, FSA_OK) := evalExtInvs_{tag}_of_ir _ _ hinv_post hrel_f')
                        lines.append(f'{p_ind}exact ⟨{{ m1 with state := {to_st} }}, em1, _, evalExtRunAction_ok_check_of_stmts rfl hst_eq rfl hinv_f, ht_ok, hrel_f, hem_f, hsn⟩')
                    else:
                        lines.append(f'{p_ind}exact ⟨{{ m1 with state := {to_st} }}, em1, _, evalExtRunAction_ok_of_stmts rfl hst_eq rfl, ht_ok, hrel_f, hem_f, hsn⟩')

            def _emit_action_hwk_and_proof(p_ind: str) -> None:
                _ir_acts_cur = rdef.get('actions', [])
                if (
                    (len(acts_ast) > 16 or has_bc_r)
                    and not has_arm
                    and not has_cap
                    and len(acts_ast) == len(_ir_acts_cur)
                    and all(
                        s['kind'] in ('assign_svar', 'assign_bvar', 'if_append_bvar', 'cancel_timer')
                        or (s['kind'] == 'emit_block' and s.get('call', {}).get('kind') == 'call_push_msg')
                        for s in acts_ast
                    )
                ):
                    _emit_lockstep_action_proof(p_ind)
                    return
                def _compute_inv_sr_tail() -> dict[int, tuple[int, int]]:
                    _out_r: dict[int, tuple[int, int]] = {}
                    _lo_i64, _hi_i64 = -(1 << 63), (1 << 63) - 1
                    _ir_to_c = {gi: ci for ci, gi in enumerate(svar_ir_slots)}
                    def _w(e: Any) -> None:
                        if not isinstance(e, dict): return
                        op = e.get('op'); args_i = e.get('args', [])
                        if op == 'and':
                            for a in args_i: _w(a)
                        elif op in ('ge', 'le') and len(args_i) == 2 and isinstance(args_i[0], dict) and 'var' in args_i[0] and isinstance(args_i[1], int):
                            gi = var_to_ir_slot.get(args_i[0]['var'])
                            if gi in _ir_to_c and var_types[gi] == 'int':
                                ci = _ir_to_c[gi]
                                lo, hi = _out_r.get(ci, (_lo_i64, _hi_i64))
                                if op == 'ge': lo = max(lo, args_i[1])
                                else: hi = min(hi, args_i[1])
                                _out_r[ci] = (lo, hi)
                    for _inv in model.get('invariants', []):
                        _w(_inv.get('assert'))
                    return {k: v for k, v in _out_r.items() if v[0] > _lo_i64 or v[1] < _hi_i64}
                inv_sr_tail = _compute_inv_sr_tail()
                # 1. Prove `hrel_b`
                lines.append(f'{p_ind}have hrel_b : ExtTimedStateRelM {c_base} {s_base} := ' +
                             (f'rel_cancel_timer _ _ {firing_ti} (rel_set_now c s nowMs hrel hni64) (by decide)'
                              if is_tmr else 'rel_set_now c s nowMs hrel hni64'))
                # 2. Construct concrete `snap0`, `em0`, `hwk`, `hsn`, `hinv_post`, and `ht_ok`
                #    Using `armTimer_ok_of_pos` + 3-pass `Decidable` simplification so computed/multi-arm delays reduce cleanly.
                _arm_pos_tactic = (
                    f'(by simp only [TypedMachine.eval, TypedMachine.context, {r_ir_simp}'
                    f'eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_minimum_eq, eval_choose_eq, eval_intLe_as_ge, eval_intGe_as_le, eval_add_eq, eval_sub_eq, eval_mul_eq]; '
                    f'simp only [TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq{val_eq_suffix}]; '
                    f'(try simp only [setValue, hargs]); '
                    f'(try simp only [int_min_def, ge_iff_le, decide_eq_true_eq, decide_eq_false_iff_not, Int.ofNat_eq_natCast, Int.reduceAdd, Int.reduceSub, Int.reduceMul, ↓reduceIte]); '
                    f'repeat (first | omega | split))'
                )
                lines.append(f'{p_ind}have hwk_ex : ∃ snap em, work Approved.rule_{ri}.actions (withoutFiring {{ s with now := nowMs }} {firing_lean}) {fields_expr} [] = .ok (snap, em) ∧ snap.now = nowMs := by')
                lines.append(f'{p_ind}  simp only [Approved.rule_{ri}, withoutFiring, work, cancelTimer, {r_ir_simp}TypedMachine.eval, TypedMachine.context]')
                if has_arm:
                    lines.append(f'{p_ind}  repeat (rw [armTimer_ok_of_pos _ _ _ {_arm_pos_tactic}]; (try dsimp only [work, cancelTimer]))')
                lines.append(f'{p_ind}  exact ⟨_, _, rfl, by simp⟩')
                lines.append(f'{p_ind}rcases hwk_ex with ⟨snap0, em0, hwk, hsn⟩')
                lines.append(f'{p_ind}have hwk_s := hwk')
                lines.append(f'{p_ind}simp only [Approved.rule_{ri}, withoutFiring, work, cancelTimer, {r_ir_simp}TypedMachine.eval, TypedMachine.context] at hwk_s')
                if has_arm:
                    lines.append(f'{p_ind}repeat (rw [armTimer_ok_of_pos _ _ _ {_arm_pos_tactic}] at hwk_s; (try dsimp only [work, cancelTimer] at hwk_s))')
                lines.append(f'{p_ind}try simp only [setValue, TypedIR.eval, TypedIR.getValue{val_eq_suffix}] at hwk_s')
                lines.append(f'{p_ind}try simp only [hargs] at hwk_s')
                lines.append(f'{p_ind}injection hwk_s with hpair')
                lines.append(f'{p_ind}have hsnap_eq := congrArg Prod.fst hpair; have hem_eq := congrArg Prod.snd hpair; dsimp only at hsnap_eq hem_eq')
                lines.append(f'{p_ind}clear hpair')
                lines.append(f'{p_ind}have hinv_post : invariantsHold Approved.model {{ snap0 with state := Approved.rule_{ri}.target }} = true := by')
                lines.append(f'{p_ind}  rw [← hsnap_eq]')
                to_nat_lit_rws = ', '.join(f'show Int.toNat {n} = {n} from rfl' for n in sorted(set(bvar_caps + [0])))
                if hinv_extract_ok:
                    lines.append(f'{p_ind}  apply facts_to_hinv')
                    _bsl_p = (byte_slice_len_rws + ', ') if byte_slice_len_rws else ''
                    lines.append(f'{p_ind}  simp only [Approved.rule_{ri}, setValue, Value, {_bsl_p}fsaSliceSub_len_le_count, List.length_take, List.length_drop, List.length_cons, List.length_nil, List.length_replicate, byteSlice, int_toNat_lit, Int.toNat_natCast, {to_nat_lit_rws}, Nat.reduceEqDiff, ↓reduceIte{val_eq_suffix}]')
                    lines.append(f'{p_ind}  try simp only [hargs]')
                    lines.append(f'{p_ind}  repeat\' (apply And.intro)')
                    lines.append(f'{p_ind}  all_goals (revert hinv hg; simp only [Value, equalValue_int_eq, equalValue_oct_eq, fsaPack8_len, fsaPack16_len, fsaPack32_len, valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, apply_ite List.length, List.length_take, List.length_drop, List.length_cons, List.length_nil, List.length_replicate, decide_eq_true_any, decide_eq_false_any, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, Int.toNat_natCast, {to_nat_lit_rws}, and_assoc, and_imp]; intros; first | omega | (split <;> omega) | (simp only [ValueOps.seqDistance, ValueOps.seqAdd]; omega))')
                else:
                    lines.append(f'{p_ind}  simp only [invariantsHold, Approved.model, Approved.rule_{ri}, {ri_inv_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context, eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge]')
                    lines.append(f'{p_ind}  simp only [TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, byteSlice, List.length_take, List.length_drop, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.reduceEqDiff, ↓reduceIte{val_eq_suffix}]')
                    lines.append(f'{p_ind}  try simp only [hargs]')
                    lines.append(f'{p_ind}  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, decide_eq_true_eq, decide_eq_false_iff_not]')
                    lines.append(f'{p_ind}  repeat\' (apply And.intro)')
                    lines.append(f'{p_ind}  all_goals (try (first | rfl | decide | exact hinv.1 | exact hinv.2.1 | exact hinv.2.2.1 | exact hinv.2.2.2.1.1 | exact hinv.2.2.2.1.2 | exact hinv.2.2.2.2.1 | exact hinv.2.2.2.2.2))')
                    lines.append(f'{p_ind}  all_goals (try simp only [Value, {byte_slice_len_rws}, fsaSliceSub_len_le_count, List.length_take, List.length_drop, List.length_cons, List.length_nil, byteSlice, int_toNat_lit, Int.toNat_natCast, {to_nat_lit_rws}, decide_eq_true_eq, ge_iff_le])')
                    lines.append(f'{p_ind}  all_goals (revert hinv hg; simp only [Value, equalValue_int_eq, equalValue_oct_eq, fsaPack8_len, fsaPack16_len, fsaPack32_len, valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, apply_ite List.length, List.length_take, List.length_drop, List.length_cons, List.length_nil, List.length_replicate, decide_eq_true_any, decide_eq_false_any, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, Int.toNat_natCast, {to_nat_lit_rws}, and_assoc, and_imp]; intros; first | omega | (split <;> omega) | (simp only [ValueOps.seqDistance, ValueOps.seqAdd]; omega))')
                lines.append(f'{p_ind}have ht_ok := runRule_of_work_ok Approved.model {{ s with now := nowMs }} Approved.rule_{ri} {fields_expr} {ei} {firing_lean} _ _ hwk hinv_post')

                # 3. Flatten action statements identically to `_TimedExtLowerer._emit_stmt_list`.
                helpers_m = pb_m['expr_helpers']
                byte_lits_m = pb_m['byte_literals']
                push_msgs_m = pb_m['push_msgs']
                etmpls_m = pb_m['etmpls']
                byte_cap_int = _macro_int(parsed_by_mode[mode]['build_config']['macros'], f'{pfx_u}_BYTE_CAP', int(pb_m.get('byte_cap', model.get('byte_cap', 64))))
                _tmp_low = _TimedExtLowerer(parsed_by_mode[mode])
                to_nat_lit_rws = ', '.join(f'show Int.toNat {n} = {n} from rfl' for n in sorted(set(bvar_caps + [0])))
                _loc_cnt = [0, 0]  # [next_int, next_bytes]
                flat_stmts: list[tuple[Any, ...]] = []

                def _flatten(st_list: list[dict[str, Any]], venv: dict[str, tuple[str, Any]]) -> None:
                    for st in st_list:
                        sk = st['kind']
                        if sk == 'assign_svar':
                            flat_stmts.append(('assign_svar', int(st['slot']), st['value'], dict(venv)))
                        elif sk == 'assign_bvar':
                            flat_stmts.append(('assign_bvar', int(st['slot']), st['value'], dict(venv)))
                        elif sk == 'append_bvar':
                            flat_stmts.append(('append_bvar', int(st['slot']), st['value'], int(st['max_len']), dict(venv)))
                        elif sk == 'if_append_bvar':
                            flat_stmts.append(('if_append_bvar', st['cond'], int(st['slot']), st['value'], int(st['max_len']), dict(venv)))
                        elif sk == 'zero_svars':
                            flat_stmts.append(('zero_svars', [int(x) for x in st['slots']]))
                        elif sk == 'arm_timer':
                            flat_stmts.append(('arm_timer', int(st['timer']), st['delay'], dict(venv)))
                        elif sk == 'cancel_timer':
                            flat_stmts.append(('cancel_timer', int(st['timer'])))
                        elif sk == 'assign_block':
                            blk_env = dict(venv)
                            for loc in st['locals']:
                                is_b = 'fsa_slice_t' in loc['c_type'] or _tmp_low._is_bytes_expr(loc['expr'], {k: (v[0], '') for k, v in blk_env.items()})
                                if is_b:
                                    lid = _loc_cnt[1]; _loc_cnt[1] += 1
                                    flat_stmts.append(('let_bytes', lid, loc['expr'], dict(blk_env)))
                                    blk_env[loc['name']] = ('b', ('loc', lid))
                                else:
                                    lid = _loc_cnt[0]; _loc_cnt[0] += 1
                                    flat_stmts.append(('let_int', lid, loc['expr'], dict(blk_env)))
                                    blk_env[loc['name']] = ('i', ('loc', lid))
                            _flatten(st['stmts'], blk_env)
                        elif sk == 'emit_block':
                            blk_env = dict(venv)
                            for loc in st['locals']:
                                is_b = 'fsa_slice_t' in loc['c_type'] or _tmp_low._is_bytes_expr(loc['expr'], {k: (v[0], '') for k, v in blk_env.items()})
                                if is_b:
                                    lid = _loc_cnt[1]; _loc_cnt[1] += 1
                                    flat_stmts.append(('let_bytes', lid, loc['expr'], dict(blk_env)))
                                    blk_env[loc['name']] = ('b', ('loc', lid))
                                else:
                                    lid = _loc_cnt[0]; _loc_cnt[0] += 1
                                    flat_stmts.append(('let_int', lid, loc['expr'], dict(blk_env)))
                                    blk_env[loc['name']] = ('i', ('loc', lid))
                            call = st['call']
                            if call['kind'] == 'call_push_msg':
                                pm = push_msgs_m[call['callee']]
                                f_list = [(fspec['ctor'] == 'fsa_rt_pe_bytes', call['args'][fspec['slot']], dict(blk_env)) for fspec in pm['fields']]
                                flat_stmts.append(('push_emit', int(pm['msg_id']), f_list))
                            elif call['kind'] == 'call_etmpl':
                                et = etmpls_m[call['callee']]
                                lead_skip = int(et.get('lead_skip', 3))
                                et_env: dict[str, tuple[str, Any]] = {}
                                for p_idx, pn in enumerate(et['params'][lead_skip:]):
                                    aexpr = call['args'][p_idx]
                                    if _tmp_low._is_bytes_expr(aexpr, {k: (v[0], '') for k, v in blk_env.items()}):
                                        et_env[pn] = ('b', ('inline', aexpr, dict(blk_env)))
                                    else:
                                        et_env[pn] = ('i', ('inline', aexpr, dict(blk_env)))
                                for loc in et['locals']:
                                    is_b = 'fsa_slice_t' in loc['c_type'] or _tmp_low._is_bytes_expr(loc['expr'], {k: (v[0], '') for k, v in et_env.items()})
                                    if is_b:
                                        lid = _loc_cnt[1]; _loc_cnt[1] += 1
                                        flat_stmts.append(('let_bytes', lid, loc['expr'], dict(et_env)))
                                        et_env[loc['name']] = ('b', ('loc', lid))
                                    else:
                                        lid = _loc_cnt[0]; _loc_cnt[0] += 1
                                        flat_stmts.append(('let_int', lid, loc['expr'], dict(et_env)))
                                        et_env[loc['name']] = ('i', ('loc', lid))
                                for em in et['emits']:
                                    pm = push_msgs_m[em['push_fn']]
                                    f_list = [(fspec['ctor'] == 'fsa_rt_pe_bytes', em['args'][fspec['slot']], dict(et_env)) for fspec in pm['fields']]
                                    flat_stmts.append(('push_emit', int(pm['msg_id']), f_list))
                            else:
                                raise ValueError(f'Unsupported emit block call: {call}')
                        else:
                            raise ValueError(f'Unsupported timed ext action stmt: {st}')

                _flatten(acts_ast, {})

                # Track active bindings for clean O(k) side-condition discharge
                bind_eq_hyps: list[str] = []
                rng_hyps: list[str] = []
                sv_br_facts: list[str] = []
                len_hyps: list[str] = [f'hbv_len_{ci}' for ci in range(num_bvars)]
                for ci in range(num_bvars):
                    len_hyps.append(f'hbv_{ci}.2')
                ev_b_caps: list[str] = []
                if not is_tmr:
                    for fi_b, fk_b in enumerate(ev_kinds[ei]):
                        if fk_b == 3:
                            ev_b_caps.append(f'b{fi_b}')

                _sc_cnt = [0]
                def _fsc() -> str:
                    nm = f'_asc_{_sc_cnt[0]}'
                    _sc_cnt[0] += 1
                    return nm

                _base_env_rw = (
                    f'setExtSVar, setExtBVar, setExtActive, setExtTimer, setLocInt, setLocBytes, '
                    f'setExtSVar_nowMs, setExtBVar_nowMs, setExtActive_nowMs, setExtTimer_nowMs, '
                    f'argsToEnv, emptyEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, '
                    f'Nat.reduceEqDiff, ↓reduceIte'
                )

                def _ctx_simp(sc_hyps: list[str], *, include_eqs: bool = True) -> str:
                    eqs = (', ' + ', '.join(bind_eq_hyps)) if (include_eqs and bind_eq_hyps) else ''
                    _locs = list(sc_hyps) + (list(rng_hyps) if include_eqs else [])
                    loc = f'at {" ".join(_locs)} ⊢' if _locs else 'at *'
                    return (
                        f'(try simp only [{_base_env_rw}, fsaMin_eq_min, int_min_def, fsaPack8_len, fsaPack16_len, fsaPack32_len, '
                        f'ValueOps.pack8, ValueOps.pack16, ValueOps.pack32, List.flatten_cons, List.flatten_nil, '
                        f'List.length_append, List.length_cons, List.length_nil, apply_ite List.length, '
                        f'{byte_slice_len_rws}, fsaSliceSub_len_le_count, byteSlice, List.length_take, List.length_drop, '
                        f'{to_nat_lit_rws}, Nat.sub_zero, Int.ofNat_eq_natCast, ge_iff_le, '
                        f'Bool.and_eq_true, Bool.or_eq_false_iff, Bool.not_eq_true\', decide_eq_true_eq, decide_eq_false_iff_not, Int.reduceAdd, Int.reduceSub'
                        f'{eqs}] {loc}); '
                    )

                _bytes_ub_map: dict[str, int] = {}
                _bytes_sym_ub_map: dict[str, tuple[int, list[str]]] = {}

                def _sym_bytes_ub(bx: Any, venv_in: dict[str, tuple[str, Any]] | None = None, _depth: int = 0) -> tuple[int, list[str]] | None:
                    if not isinstance(bx, dict) or _depth > 16:
                        return None
                    bk = bx.get('kind', '')
                    if bk == 'bytes_empty':
                        return (0, [])
                    if bk == 'lit_bytes':
                        return (int(bx['len']), [])
                    if bk == 'bvar':
                        return (int(bvar_caps[int(bx['slot'])]), [])
                    if bk == 'ev_bytes':
                        return (0, [f'b{int(bx["slot"])}.length'])
                    if bk == 'var' and venv_in and bx.get('name') in venv_in:
                        kv, rv = venv_in[bx['name']]
                        if kv == 'b':
                            if rv[0] == 'loc':
                                lk = f'_lb_{rv[1]}'
                                if lk in _bytes_ub_map and _bytes_ub_map[lk] < byte_cap_int:
                                    return (_bytes_ub_map[lk], [])
                                if lk in _bytes_sym_ub_map:
                                    return _bytes_sym_ub_map[lk]
                                return (0, [f'{lk}.length'])
                            if rv[0] == 'inline':
                                return _sym_bytes_ub(rv[1], rv[2], _depth + 1)
                        return None
                    if bk == 'rt_slice':
                        cnt = bx.get('count')
                        inner = _sym_bytes_ub(bx.get('arg'), venv_in, _depth + 1)
                        if isinstance(cnt, dict) and cnt.get('kind') == 'int':
                            cv = max(0, int(cnt['value']))
                            if inner is not None and not inner[1]:
                                return (min(cv, inner[0]), [])
                            return (cv, [])
                        return inner
                    if bk == 'pack8':
                        return (1, [])
                    if bk == 'pack16':
                        return (2, [])
                    if bk == 'pack32':
                        return (4, [])
                    if bk == 'pack_parts':
                        tot = 0
                        for pr in (bx.get('parts') or []):
                            if isinstance(pr, dict) and 'bits' in pr:
                                tot += int(pr['bits']) // 8
                            elif isinstance(pr, dict) and 'width' in pr:
                                tot += int(pr['width']) // 8
                            else:
                                return None
                        return (tot, [])
                    if bk == 'byte_array_lit':
                        return (len(bx.get('elements') or []), [])
                    if bk in ('concatv', 'rt_concat'):
                        tc = 0
                        ts: list[str] = []
                        for p in (bx.get('parts') or []):
                            sub = _sym_bytes_ub(p, venv_in, _depth + 1)
                            if sub is None:
                                return None
                            tc += sub[0]
                            ts.extend(sub[1])
                        return (tc, ts)
                    if bk == 'rt_cat':
                        s1 = _sym_bytes_ub(bx.get('lhs'), venv_in, _depth + 1)
                        s2 = _sym_bytes_ub(bx.get('rhs'), venv_in, _depth + 1)
                        if s1 is None or s2 is None:
                            return None
                        return (s1[0] + s2[0], s1[1] + s2[1])
                    if bk == 'ite':
                        s1 = _sym_bytes_ub(bx.get('then'), venv_in, _depth + 1)
                        s2 = _sym_bytes_ub(bx.get('else'), venv_in, _depth + 1)
                        if s1 is None or s2 is None:
                            return None
                        if sorted(s1[1]) == sorted(s2[1]):
                            return (max(s1[0], s2[0]), s1[1])
                        return None
                    if bk == 'helper_call' and bx.get('callee') in helpers_m:
                        h = helpers_m[bx['callee']]
                        sub_v = dict(venv_in or {})
                        for pname, aexpr in zip(h['params'], bx.get('args', [])):
                            if pname in ('m', 'ev', 'rt'):
                                continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in sub_v.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv_in or {})))
                        return _sym_bytes_ub(h['expr'], sub_v, _depth + 1)
                    return None

                def _static_bytes_ub(bx: Any, venv_in: dict[str, tuple[str, Any]] | None = None, _depth: int = 0) -> int:
                    if not isinstance(bx, dict) or _depth > 16:
                        return byte_cap_int
                    bk = bx.get('kind', '')
                    if bk == 'bytes_empty':
                        return 0
                    if bk == 'lit_bytes':
                        return int(bx['len'])
                    if bk == 'bvar':
                        return int(bvar_caps[int(bx['slot'])])
                    if bk == 'ev_bytes':
                        return byte_cap_int
                    if bk == 'var' and venv_in and bx.get('name') in venv_in:
                        kv, rv = venv_in[bx['name']]
                        if kv == 'b':
                            if rv[0] == 'loc':
                                return _bytes_ub_map.get(f'_lb_{rv[1]}', byte_cap_int)
                            if rv[0] == 'inline':
                                return _static_bytes_ub(rv[1], rv[2], _depth + 1)
                        return byte_cap_int
                    if bk == 'rt_slice':
                        arg_ub = _static_bytes_ub(bx.get('arg'), venv_in, _depth + 1)
                        cnt = bx.get('count')
                        if isinstance(cnt, dict) and cnt.get('kind') == 'int':
                            cv = int(cnt['value'])
                            return max(0, min(cv, arg_ub))
                        return arg_ub
                    if bk in ('pack8',):
                        return 1
                    if bk in ('pack16',):
                        return 2
                    if bk in ('pack32',):
                        return 4
                    if bk == 'pack_parts':
                        tot = 0
                        for pr in (bx.get('parts') or []):
                            if isinstance(pr, dict) and 'bits' in pr:
                                tot += int(pr['bits']) // 8
                            elif isinstance(pr, dict) and 'width' in pr:
                                tot += int(pr['width']) // 8
                            else:
                                return byte_cap_int
                        return tot
                    if bk == 'byte_array_lit':
                        return len(bx.get('elements') or [])
                    if bk in ('concatv', 'rt_concat'):
                        return sum(_static_bytes_ub(p, venv_in, _depth + 1) for p in (bx.get('parts') or []))
                    if bk == 'rt_cat':
                        return _static_bytes_ub(bx.get('lhs'), venv_in, _depth + 1) + _static_bytes_ub(bx.get('rhs'), venv_in, _depth + 1)
                    if bk == 'ite':
                        return max(_static_bytes_ub(bx.get('then'), venv_in, _depth + 1), _static_bytes_ub(bx.get('else'), venv_in, _depth + 1))
                    if bk == 'helper_call' and bx.get('callee') in helpers_m:
                        h = helpers_m[bx['callee']]
                        sub_v = dict(venv_in or {})
                        for pname, aexpr in zip(h['params'], bx.get('args', [])):
                            if pname in ('m', 'ev', 'rt'):
                                continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in sub_v.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv_in or {})))
                        return _static_bytes_ub(h['expr'], sub_v, _depth + 1)
                    return byte_cap_int

                def _mk_arg_cap_pf(arg_x: dict[str, Any], venv_in: dict[str, tuple[str, Any]], sc_hyps: list[str]) -> str:
                    ak = arg_x.get('kind', '')
                    if ak == 'var' and arg_x.get('name') in venv_in:
                        kv, rv = venv_in[arg_x['name']]
                        if kv == 'b' and rv[0] == 'inline':
                            return _mk_arg_cap_pf(rv[1], rv[2], sc_hyps)
                        if kv == 'b' and rv[0] == 'loc':
                            lid_ = rv[1]
                            if f'_hlen_lb_{lid_}' in len_hyps:
                                return f'(by dsimp only [cModule_{tag}]; (try simp only [setLocInt, setLocBytes, Nat.reduceEqDiff, ↓reduceIte]); have := _hlen_lb_{lid_}; omega)'
                    if ak in ('bytes_empty', 'lit_bytes'):
                        return f'(by dsimp only [cModule_{tag}]; (try simp); try decide)'
                    if ak in ('pack8', 'pack16', 'pack32'):
                        return f'(by dsimp only [cModule_{tag}]; (try simp only [valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len]); omega)'
                    if ak == 'ev_bytes':
                        return f'(by dsimp only [cModule_{tag}]; (try simp only [setLocInt, setLocBytes, argsToEnv, List.getElem?_cons_zero, List.getElem?_cons_succ]); omega)'
                    if ak == 'bvar':
                        return f'(by dsimp only [cModule_{tag}]; (try simp only [setExtSVar, setExtBVar, setExtActive, setExtTimer, setExtSVar_nowMs, setExtBVar_nowMs, setExtActive_nowMs, setExtTimer_nowMs, Nat.reduceEqDiff, ↓reduceIte]); omega)'
                    return _mk_cap_pf(sc_hyps)

                def _mk_cap_pf(sc_hyps: list[str], expand_eqs: bool = True, only_eqs: list[str] | None = None) -> str:
                    _use_eqs = only_eqs if only_eqs is not None else bind_eq_hyps
                    eqs = (', ' + ', '.join(_use_eqs)) if (expand_eqs and _use_eqs) else ''
                    len_simp = (
                        f'List.length_append, List.length_cons, List.length_nil, apply_ite List.length, '
                        f'valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, fsaPack8_len, fsaPack16_len, fsaPack32_len, '
                        f'List.flatten_cons, List.flatten_nil, byteSlice, List.length_take, List.length_drop, '
                        f'{to_nat_lit_rws}, int_toNat_lit, Int.toNat_natCast, Nat.sub_zero, Nat.reduceAdd, Nat.add_assoc, '
                        f'Int.ofNat_eq_natCast, Int.reduceLT, Int.reduceLE, Int.reduceEq, ↓reduceIte'
                    )
                    split_simp = (
                        f'List.length_append, List.length_cons, List.length_nil, apply_ite List.length, '
                        f'valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, fsaPack8_len, fsaPack16_len, fsaPack32_len, '
                        f'List.flatten_cons, List.flatten_nil, int_toNat_lit, Int.toNat_natCast, Nat.reduceAdd, Nat.add_assoc'
                    )
                    if expand_eqs:
                        # Fast path first (never expands huge `_hlb_*` ASTs when tight `_hlen_tight_lb_*` suffices!)
                        fast_len_simp = (
                            f'List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, '
                            f'List.length_append, List.length_cons, List.length_nil, List.length_replicate, apply_ite List.length, '
                            f'valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, fsaPack8_len, fsaPack16_len, fsaPack32_len, '
                            f'byteSlice, List.length_take, List.length_drop, {to_nat_lit_rws}, int_toNat_lit, Int.toNat_natCast, Nat.sub_zero, Nat.zero_add, Nat.add_zero, Nat.reduceAdd'
                        )
                        return (
                            f'(by (try dsimp only [cModule_{tag}]); '
                            f'first '
                            f'| ((try simp only [{_base_env_rw}, List.getD_eq_getElem?_getD, Option.getD_some]); (try simp only [{fast_len_simp}]); omega) '
                            f'| ((try simp only [{_base_env_rw}, List.getD_eq_getElem?_getD, Option.getD_some]); (try simp only [{len_simp}, List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]); first | omega | (split <;> ((try simp only [{split_simp}]); omega)) | (revert hinv hg; simp only [Value, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, and_assoc, and_imp]; intros; first | omega | (split <;> ((try simp only [{split_simp}]); omega)))) '
                            f'| ((try simp only [{_base_env_rw}, List.getD_eq_getElem?_getD, Option.getD_some{eqs}]); (try simp only [{len_simp}]); first | omega | (split <;> ((try simp only [{split_simp}]); omega)) | decide | '
                            f'(revert hinv hg; simp only [Value, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, and_assoc, and_imp]; intros; first | omega | (split <;> ((try simp only [{split_simp}]); omega)))))'
                        )
                    return (
                        f'(by (try dsimp only [cModule_{tag}]); '
                        f'(try simp only [{_base_env_rw}, List.getD_eq_getElem?_getD, Option.getD_some]); '
                        f'(try simp only [{len_simp}]); '
                        f'first | omega | (split <;> ((try simp only [{split_simp}]); omega)) | decide)'
                    )

                def _collect_br_facts(ix_node: Any, venv_in: dict[str, tuple[str, Any]] | None = None) -> list[str]:
                    _br_facts: list[str] = []
                    def _init_map(vv: dict[str, tuple[str, Any]] | None) -> dict[str, Any]:
                        out_m: dict[str, Any] = {}
                        if not vv:
                            return out_m
                        for kk, (_, rv) in vv.items():
                            if isinstance(rv, tuple) and rv[0] == 'inline':
                                out_m[kk] = rv[1]
                        return out_m
                    def _resolve_node(nd: Any, env_map: dict[str, Any]) -> Any:
                        seen = set()
                        while isinstance(nd, dict) and nd.get('kind') == 'var' and nd.get('name') in env_map and nd.get('name') not in seen:
                            seen.add(nd['name'])
                            nd = env_map[nd['name']]
                        return nd
                    def _scan_br(node: Any, env_map: dict[str, Any]) -> None:
                        if not isinstance(node, dict):
                            return
                        nk = node.get('kind', '')
                        if nk == 'helper_call' and node.get('callee') in helpers_m:
                            hh = helpers_m[node['callee']]
                            sub_map = dict(env_map)
                            for pname, aexpr in zip(hh['params'], node.get('args', [])):
                                if pname in ('m', 'ev', 'rt'):
                                    continue
                                sub_map[pname] = _resolve_node(aexpr, env_map)
                            for loc in (hh.get('locals') or []):
                                sub_map[loc['name']] = loc['expr']
                            _scan_br(hh['expr'], sub_map)
                            return
                        if nk in ('fsa_rt_u32be', 'rt_u32be', 'fsa_rt_u16be', 'rt_u16be', 'fsa_rt_at', 'rt_at'):
                            span = 4 if 'u32be' in nk else (2 if 'u16be' in nk else 1)
                            off_n = _resolve_node(node.get('offset'), env_map)
                            arg_n = _resolve_node(node.get('arg'), env_map)
                            if isinstance(off_n, dict) and off_n.get('kind') == 'int' and isinstance(arg_n, dict):
                                ov = int(off_n['value'])
                                ak = arg_n.get('kind')
                                bt = None
                                if ak == 'ev_bytes':
                                    bt = f'b{arg_n["slot"]}'
                                elif ak == 'bvar':
                                    bt = f'(s.values.buffers {bvar_ir_slots[int(arg_n["slot"])]})'
                                if bt is not None:
                                    for j in range(span):
                                        _br_facts.append(f'have := fsa_byteAt_range {bt} {ov + j}; ')
                        for v in node.values():
                            if isinstance(v, dict):
                                _scan_br(v, env_map)
                            elif isinstance(v, list):
                                for it in v:
                                    _scan_br(it, env_map)
                    _scan_br(ix_node, _init_map(venv_in))
                    return list(dict.fromkeys(_br_facts))

                def _mk_i64_pf(ix: dict[str, Any], sc_hyps: list[str], venv_in: dict[str, tuple[str, Any]] | None = None) -> str:
                    k = ix['kind']
                    if k == 'int':
                        return '(by unfold inI64 Int64Min Int64Max; decide)'
                    if k in ('fsa_rt_at', 'rt_at'):
                        return '(inI64_byteAt _ _)'
                    if k == 'trunc_u':
                        mod_v = int(ix['modulus'])
                        return f'(by have _ht := fsaTruncU_range {mod_v} _ (by decide); unfold inI64 Int64Min Int64Max; omega)'
                    if k in ('fsa_rt_u16be', 'rt_u16be'):
                        return '(by have _hu16 := u16be_range _ _; unfold inI64 Int64Min Int64Max; omega)'
                    if k in ('fsa_rt_u32be', 'rt_u32be'):
                        return '(by have _hu32 := u32be_range _ _; unfold inI64 Int64Min Int64Max; omega)'
                    _br_s = ''.join(_collect_br_facts(ix, venv_in))
                    return (
                        f'(by unfold inI64 Int64Min Int64Max at *; '
                        f'{_ctx_simp(sc_hyps)}'
                        f'{_br_s}'
                        f'first | exact ⟨by decide, by decide⟩ | exact ⟨by omega, by omega⟩ | '
                        f'(have := fsaBitAndU32_nonneg _ _; have := fsaBitAndU32_255_le _; constructor <;> omega) | '
                        f'((try simp only [fsaTruncU_eq_emod _ _ (by decide)] at *); unfold fsaShr at *; constructor <;> omega) | '
                        f'(constructor <;> (first | omega | (repeat (first | omega | (have := u32be_range _ _; omega) | (have := u16be_range _ _; omega) | (have := fsa_byteAt_range _ _; omega))))))'
                    )

                def _mk_nn_pf(sc_hyps: list[str]) -> str:
                    return (
                        f'(by {_ctx_simp(sc_hyps)}'
                        f'first | decide | apply fsa_checksum_nonneg | apply fsaBitAndU32_nonneg | (have _hb := fsa_byteAt_range _ _; omega) | (apply fsaTruncU_nonneg _ _ (by decide)) | (apply fsaShr_nonneg_of_nonneg _ _ (by omega)) | (split <;> first | decide | apply fsa_checksum_nonneg | apply fsaBitAndU32_nonneg | (have _hb := fsa_byteAt_range _ _; omega) | (apply fsaTruncU_nonneg _ _ (by decide)) | (apply fsaShr_nonneg_of_nonneg _ _ (by omega)) | omega) | omega)'
                    )

                def _mk_lookup_eq(fn: str, idx: int) -> str:
                    eqs = (', ' + ', '.join(f'hsv_{ci}.1' for ci in range(num_svars)) if num_svars else '')
                    eqsb = (', ' + ', '.join(f'hbv_{ci}.1' for ci in range(num_bvars)) if num_bvars else '')
                    return f'({fn} {idx})'

                def _b_ok(x: dict[str, Any], venv: dict[str, tuple[str, Any]], sc_hyps: list[str]) -> str:
                    k = x['kind']
                    if k == 'bytes_empty':
                        return '(evalExtB_lit_eq ([] : Bytes))'
                    if k == 'lit_bytes':
                        return f'(evalExtB_lit_eq {_lbytes(byte_lits_m[x["name"]][:x["len"]])})'
                    if k == 'bvar':
                        return f'(evalExtB_bvar_eq {x["slot"]})'
                    if k == 'ev_bytes':
                        return f'(evalExtB_evBytes_eq {x["slot"]})'
                    if k == 'var':
                        kind_v, ref_v = venv[x['name']]
                        assert kind_v == 'b', f'Expected bytes var {x["name"]}'
                        if ref_v[0] == 'loc':
                            return f'(evalExtB_locBytes_eq {ref_v[1]})'
                        return _b_ok(ref_v[1], ref_v[2], sc_hyps)
                    if k == 'rt_slice':
                        return f'(evalExtB_rtSlice_eq {_b_ok(x["arg"], venv, sc_hyps)} {_i_ok(x["offset"], venv, sc_hyps)} {_i_ok(x["count"], venv, sc_hyps)} {_mk_arg_cap_pf(x["arg"], venv, sc_hyps)})'
                    if k == 'rt_concat':
                        bl = 'evalExtBList_nil'
                        for p in reversed(x['parts']):
                            bl = f'(evalExtBList_cons {_b_ok(p, venv, sc_hyps)} {bl})'
                        return f'(evalExtB_concatv_eq {bl} {_mk_cap_pf(sc_hyps)})'
                    if k in ('pack8', 'pack16', 'pack32'):
                        return f'(evalExtB_{k}_eq {_i_ok(x["arg"], venv, sc_hyps)})'
                    if k == 'byte_array_lit':
                        pl = 'evalExtPackList_nil'
                        for el in reversed(x['elements']):
                            if el['kind'] == 'byte_const':
                                ie = f'(evalExtI_lit_eq {el["value"]})'
                            else:
                                ie = _i_ok(el['expr'], venv, sc_hyps)
                            pl = f'(evalExtPackList_cons {ie} {pl})'
                        return f'(evalExtB_packParts_eq {pl})'
                    if k == 'ite':
                        h1 = _fsc(); h2 = _fsc()
                        return f'(evalExtB_iteB_sc {_p_ok(x["cond"], venv, sc_hyps)} (fun {h1} => {_b_ok(x["then"], venv, sc_hyps + [h1])}) (fun {h2} => {_b_ok(x["else"], venv, sc_hyps + [h2])}))'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        for loc in (h.get('locals') or []):
                            is_bl = 'fsa_slice_t' in loc.get('c_type', '') or _tmp_low._is_bytes_expr(loc['expr'], {kk: (vv[0], '') for kk, vv in sub_v.items()})
                            sub_v[loc['name']] = ('b' if is_bl else 'i', ('inline', loc['expr'], dict(sub_v)))
                        return _b_ok(h['expr'], sub_v, sc_hyps)
                    raise ValueError(f'Unsupported action byte expr: {x}')

                def _i_ok(x: dict[str, Any], venv: dict[str, tuple[str, Any]], sc_hyps: list[str]) -> str:
                    k = x['kind']
                    if k == 'int':
                        return f'(evalExtI_lit_eq {_lint(x["value"])})'
                    if k == 'state_var':
                        return f'(evalExtI_svar_eq {x["slot"]})'
                    if k == 'ev_i64':
                        return f'(evalExtI_evInt_eq {x["slot"]})'
                    if k == 'var':
                        kind_v, ref_v = venv[x['name']]
                        assert kind_v == 'i', f'Expected int var {x["name"]}'
                        if ref_v[0] == 'loc':
                            return f'(evalExtI_locInt_eq {ref_v[1]})'
                        return _i_ok(ref_v[1], ref_v[2], sc_hyps)
                    if k == 'bytes_len':
                        return f'(evalExtI_bytesLen_eq {_b_ok(x["arg"], venv, sc_hyps)})'
                    if k in ('fsa_rt_at', 'rt_at'):
                        return f'(evalExtI_rtAt_eq {_b_ok(x["arg"], venv, sc_hyps)} {_i_ok(x["offset"], venv, sc_hyps)} {_mk_arg_cap_pf(x["arg"], venv, sc_hyps)})'
                    if k in ('fsa_rt_u16be', 'rt_u16be'):
                        return f'(evalExtI_rtU16be_eq {_b_ok(x["arg"], venv, sc_hyps)} {_i_ok(x["offset"], venv, sc_hyps)} {_mk_arg_cap_pf(x["arg"], venv, sc_hyps)} {_mk_i64_pf({"kind": "binop"}, sc_hyps)})'
                    if k in ('fsa_rt_u32be', 'rt_u32be'):
                        i64p = _mk_i64_pf({'kind': 'binop'}, sc_hyps)
                        return f'(evalExtI_rtU32be_eq {_b_ok(x["arg"], venv, sc_hyps)} {_i_ok(x["offset"], venv, sc_hyps)} {_mk_arg_cap_pf(x["arg"], venv, sc_hyps)} {i64p} {i64p} {i64p})'
                    if k == 'rt_arith':
                        op = x['op']
                        cert = bool(x.get('certified'))
                        la = _i_ok(x['lhs'], venv, sc_hyps)
                        rb = _i_ok(x['rhs'], venv, sc_hyps)
                        i64p = _mk_i64_pf({'kind': 'binop'}, sc_hyps)
                        if not cert:
                            if op == 'add': return f'(evalExtI_rtAdd_eq {la} {rb} {i64p})'
                            if op == 'sub': return f'(evalExtI_rtSub_eq {la} {rb} {i64p})'
                            if op == 'mul': return f'(evalExtI_rtMul_eq {la} {rb} {_mk_i64_pf(x["lhs"], sc_hyps)} {_mk_i64_pf(x["rhs"], sc_hyps)} {i64p})'
                        else:
                            cap_op = {'add': 'Add', 'sub': 'Sub', 'mul': 'Mul'}[op]
                            if tag == 'strict':
                                if op == 'mul':
                                    return f'(evalExtI_rtMulCert_strict rfl {la} {rb} {_mk_i64_pf(x["lhs"], sc_hyps)} {_mk_i64_pf(x["rhs"], sc_hyps)} {i64p})'
                                return f'(evalExtI_rt{cap_op}Cert_strict rfl {la} {rb} {i64p})'
                            return f'(evalExtI_rt{cap_op}Cert_fast rfl {la} {rb} {_mk_i64_pf(x["lhs"], sc_hyps)} {_mk_i64_pf(x["rhs"], sc_hyps)} {i64p})'
                    if k == 'binop':
                        op = x['op']
                        la = _i_ok(x['lhs'], venv, sc_hyps)
                        rb = _i_ok(x['rhs'], venv, sc_hyps)
                        if op in ('add', 'sub', 'mul'):
                            return f'(evalExtI_{op}_eq {la} {rb} {_mk_i64_pf(x["lhs"], sc_hyps, venv)} {_mk_i64_pf(x["rhs"], sc_hyps, venv)} {_mk_i64_pf(x, sc_hyps, venv)})'
                        if op == 'shr' and x['rhs'].get('kind') == 'int':
                            return f'(evalExtI_shr_eq {int(x["rhs"]["value"])} {la})'
                        if op == 'shl' and x['rhs'].get('kind') == 'int':
                            return f'(evalExtI_shl_eq {int(x["rhs"]["value"])} {la})'
                        if op == 'bit_or':
                            return f'(evalExtI_bitOr_eq {la} {rb})'
                        if op == 'and':
                            return f'(evalExtI_andE_eq {la} {rb})'
                        if op == 'or':
                            return f'(evalExtI_orE_eq {la} {rb})'
                        if op in ('eq', 'ne', 'lt', 'le', 'gt', 'ge'):
                            return f'(evalExtI_{op}E_eq {la} {rb})'
                    if k == 'unary' and x['op'] == 'neg':
                        return f'(evalExtI_neg_eq {_i_ok(x["arg"], venv, sc_hyps)} {_mk_i64_pf({"kind": "binop"}, sc_hyps)})'
                    if k == 'unary' and x['op'] == 'not':
                        return f'(evalExtI_notE_eq {_i_ok(x["arg"], venv, sc_hyps)})'
                    if k == 'min':
                        return f'(evalExtI_min_eq {_i_ok(x["lhs"], venv, sc_hyps)} {_i_ok(x["rhs"], venv, sc_hyps)})'
                    if k == 'trunc_u':
                        return f'(evalExtI_truncU_eq {int(x["modulus"])} {_i_ok(x["arg"], venv, sc_hyps)})'
                    if k == 'bit_and':
                        fn = 'evalExtI_bitAndU32_eq' if int(x.get('width', 64)) == 32 else 'evalExtI_bitAndU64_eq'
                        return f'({fn} {_i_ok(x["lhs"], venv, sc_hyps)} {_i_ok(x["rhs"], venv, sc_hyps)})'
                    if k == 'rt_len_cap':
                        return f'(evalExtI_rtLenCap_eq {_i_ok(x["arg"], venv, sc_hyps)} (by dsimp only [cModule_{tag}]; {_ctx_simp(sc_hyps)}omega))'
                    if k == 'rt_csum':
                        bl = 'evalExtBList_nil'
                        for p in reversed(x['parts']):
                            bl = f'(evalExtBList_cons {_b_ok(p, venv, sc_hyps)} {bl})'
                        return f'(evalExtI_rtCsumv_eq {bl} {_mk_cap_pf(sc_hyps)})'
                    if k == 'fsa_rt_csum':
                        return f'(evalExtI_rtCsum_eq {_b_ok(x["arg"], venv, sc_hyps)} {_mk_cap_pf(sc_hyps)})'
                    if k == 'slice_eq':
                        return f'(evalExtI_sliceEq_bool {_b_ok(x["lhs"], venv, sc_hyps)} {_b_ok(x["rhs"], venv, sc_hyps)})'
                    def _i_seq_ok(nd_: dict[str, Any]) -> str:
                        if nd_['kind'] == 'state_var':
                            _eqs_seq = (', ' + ', '.join(bind_eq_hyps)) if bind_eq_hyps else ''
                            return f'(by simp only [evalExtI, {_base_env_rw}{_eqs_seq}, hsv_{nd_["slot"]}.1]; rfl)'
                        if nd_['kind'] == 'ev_i64' and not is_tmr and int(nd_['slot']) < len(ev_kinds[ei]) and ev_kinds[ei][int(nd_['slot'])] == 2:
                            return f'(show evalExtI _ _ _ _ FSA_OK (.evInt {int(nd_["slot"])}) = some (Int.ofNat (fields.sequences {int(nd_["slot"])}).val, FSA_OK) from by simp only [evalExtI, {_base_env_rw}]; exact congrArg (fun x => some (x, FSA_OK)) (by simp only [hargs]))'
                        return _i_ok(nd_, venv, sc_hyps)
                    if k == 'fsa_seq_add':
                        return f'(evalExtI_seqAdd_eq {_i_seq_ok(x["lhs"])} {_i_ok(x["rhs"], venv, sc_hyps)})'
                    if k == 'fsa_seq_dist':
                        return f'(evalExtI_seqDist_eq {_i_seq_ok(x["lhs"])} {_i_seq_ok(x["rhs"])})'
                    if k == 'fsa_seq_lt':
                        return f'(evalExtI_seqLt_eq {_i_seq_ok(x["lhs"])} {_i_seq_ok(x["rhs"])})'
                    if k == 'fsa_seq_le':
                        return f'(evalExtI_seqLe_eq {_i_seq_ok(x["lhs"])} {_i_seq_ok(x["rhs"])})'
                    if k == 'fsa_seq_comparable':
                        return f'(evalExtI_seqComparable_eq {_i_seq_ok(x["lhs"])} {_i_seq_ok(x["rhs"])})'
                    if k == 'ite':
                        h1 = _fsc(); h2 = _fsc()
                        return f'(evalExtI_ite_int_sc {_p_ok(x["cond"], venv, sc_hyps)} (fun {h1} => {_i_ok(x["then"], venv, sc_hyps + [h1])}) (fun {h2} => {_i_ok(x["else"], venv, sc_hyps + [h2])}))'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        for loc in (h.get('locals') or []):
                            is_bl = 'fsa_slice_t' in loc.get('c_type', '') or _tmp_low._is_bytes_expr(loc['expr'], {kk: (vv[0], '') for kk, vv in sub_v.items()})
                            sub_v[loc['name']] = ('b' if is_bl else 'i', ('inline', loc['expr'], dict(sub_v)))
                        inner = _i_ok(h['expr'], sub_v, sc_hyps)
                        return f'(evalExtI_memo_int {h["memo_slot"]} {inner})' if h.get('memo_slot') is not None else inner
                    raise ValueError(f'Unsupported action int expr: {x}')

                def _p_ok(x: dict[str, Any], venv: dict[str, tuple[str, Any]], sc_hyps: list[str]) -> str:
                    k = x['kind']
                    if k == 'int' and x['value'] == 1:
                        return 'evalExtI_lit_true'
                    if k == 'state_var':
                        return f'(evalExtI_svar_bool {x["slot"]} (by simp [{_base_env_rw}, hsv_{x["slot"]}.1]))'
                    if k == 'ev_i64':
                        sl = int(x['slot'])
                        if not is_tmr and sl < len(ev_kinds[ei]) and ev_kinds[ei][sl] == 1:
                            return f'(evalExtI_evInt_bool (pb := fields.booleans {sl}) {sl} (by simp [{_base_env_rw}, hargs]))'
                        return f'(evalExtI_evInt_bool {sl} (by simp [{_base_env_rw}, hargs]))'
                    if k == 'unary' and x['op'] == 'not':
                        return f'(evalExtI_not_bool {_p_ok(x["arg"], venv, sc_hyps)})'
                    if k == 'binop':
                        op = x['op']
                        if op == 'and':
                            hn = _fsc()
                            return f'(evalExtI_and_bool_sc {_p_ok(x["lhs"], venv, sc_hyps)} (fun {hn} => {_p_ok(x["rhs"], venv, sc_hyps + [hn])}))'
                        if op == 'or':
                            hn = _fsc()
                            return f'(evalExtI_or_bool_sc {_p_ok(x["lhs"], venv, sc_hyps)} (fun {hn} => {_p_ok(x["rhs"], venv, sc_hyps + [hn])}))'
                        if op in ('eq', 'ne', 'le', 'ge', 'lt', 'gt'):
                            return f'(evalExtI_{op}_bool {_i_ok(x["lhs"], venv, sc_hyps)} {_i_ok(x["rhs"], venv, sc_hyps)})'
                    if k == 'slice_eq':
                        return f'(evalExtI_sliceEq_bool {_b_ok(x["lhs"], venv, sc_hyps)} {_b_ok(x["rhs"], venv, sc_hyps)})'
                    if k == 'ite':
                        h1 = _fsc(); h2 = _fsc()
                        return f'(evalExtI_ite_bool_sc {_p_ok(x["cond"], venv, sc_hyps)} (fun {h1} => {_p_ok(x["then"], venv, sc_hyps + [h1])}) (fun {h2} => {_p_ok(x["else"], venv, sc_hyps + [h2])}))'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        inner = _p_ok(h['expr'], sub_v, sc_hyps)
                        return f'(evalExtI_memo_bool {h["memo_slot"]} {inner})' if h.get('memo_slot') is not None else inner
                    raise ValueError(f'Unsupported action bool expr: {x}')

                def _b_err(x: dict[str, Any], venv: dict[str, tuple[str, Any]], ok_hyps: list[str] | None = None) -> str:
                    k = x['kind']
                    if k == 'bytes_empty': return '(evalExtB_lit_err ([] : Bytes))'
                    if k == 'lit_bytes': return f'(evalExtB_lit_err {_lbytes(byte_lits_m[x["name"]][:x["len"]])})'
                    if k == 'bvar': return f'(evalExtB_bvar_err {x["slot"]})'
                    if k == 'ev_bytes': return f'(evalExtB_evBytes_err {x["slot"]})'
                    if k == 'var':
                        kv, rv = venv[x['name']]
                        return f'(evalExtB_locBytes_err {rv[1]})' if rv[0] == 'loc' else _b_err(rv[1], rv[2], ok_hyps)
                    if k == 'rt_slice': return f'(evalExtB_rtSlice_err _hov_ne {_b_err(x["arg"], venv, ok_hyps)} {_i_err(x["offset"], venv)} {_i_err(x["count"], venv)})'
                    if k == 'rt_concat':
                        bl = 'evalExtBList_nil_err'
                        for p in reversed(x['parts']):
                            bl = f'(evalExtBList_cons_err {_b_err(p, venv, ok_hyps)} {bl})'
                        return f'(evalExtB_concatv_err _hov_ne {bl})'
                    if k in ('pack8', 'pack16', 'pack32'):
                        arg = x['arg']
                        if arg.get('kind') == 'binop' and arg.get('op') == 'add' and arg['lhs'].get('kind') == 'int' and arg['rhs'].get('kind') == 'int':
                            a_v = int(arg['lhs']['value']); b_v = int(arg['rhs']['value'])
                            return f'(evalExtB_{k}_err_of_eq (evalExtI_addE_err_lit {a_v} {b_v} (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide)) (by decide))'
                        return f'(evalExtB_{k}_err_nn {_i_err_nn(arg, venv, ok_hyps)})'
                    if k == 'byte_array_lit':
                        pl = 'evalExtPackList_nil_err'
                        for el in reversed(x['elements']):
                            if el['kind'] == 'byte_const':
                                ie = f'(evalExtI_lit_err {el["value"]})'
                            else:
                                ie = _i_err(el['expr'], venv)
                            pl = f'(evalExtPackList_cons_err {ie} {pl})'
                        return f'(evalExtB_packParts_err {pl})'
                    if k == 'ite': return f'(evalExtB_iteB_err {_i_err(x["cond"], venv)} {_b_err(x["then"], venv, ok_hyps)} {_b_err(x["else"], venv, ok_hyps)})'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        return _b_err(h['expr'], sub_v, ok_hyps)
                    raise ValueError(f'Unsupported err byte expr: {x}')

                def _i_err(x: dict[str, Any], venv: dict[str, tuple[str, Any]]) -> str:
                    k = x['kind']
                    if k == 'int': return f'(evalExtI_lit_err {_lint(x["value"])})'
                    if k == 'state_var': return f'(evalExtI_svar_err {x["slot"]})'
                    if k == 'ev_i64': return f'(evalExtI_evInt_err {x["slot"]})'
                    if k == 'var':
                        kv, rv = venv[x['name']]
                        return f'(evalExtI_locInt_err {rv[1]})' if rv[0] == 'loc' else _i_err(rv[1], rv[2])
                    if k == 'bytes_len': return f'(evalExtI_bytesLen_err {_b_err(x["arg"], venv)})'
                    if k in ('fsa_rt_at', 'rt_at'): return f'(evalExtI_rtAt_err _hov_ne {_b_err(x["arg"], venv)} {_i_err(x["offset"], venv)})'
                    if k in ('fsa_rt_u16be', 'rt_u16be'): return f'(evalExtI_rtU16be_err _hov_ne {_b_err(x["arg"], venv)} {_i_err(x["offset"], venv)})'
                    if k in ('fsa_rt_u32be', 'rt_u32be'): return f'(evalExtI_rtU32be_err _hov_ne {_b_err(x["arg"], venv)} {_i_err(x["offset"], venv)})'
                    if k == 'rt_arith':
                        op = x['op']; cert = bool(x.get('certified'))
                        la = _i_err(x['lhs'], venv); rb = _i_err(x['rhs'], venv)
                        cap_op = {'add': 'Add', 'sub': 'Sub', 'mul': 'Mul'}[op]
                        if not cert:
                            return f'(evalExtI_rt{cap_op}_err _hov_ne {la} {rb})'
                        if tag == 'strict':
                            return f'(evalExtI_rt{cap_op}Cert_strict_err rfl _hov_ne {la} {rb})'
                        lt, llo, lhi = _i_err_bd(x['lhs'], venv)
                        rt, rlo, rhi = _i_err_bd(x['rhs'], venv)
                        if op == 'add':
                            return f'(Exists.imp (fun _ h => h.1) (evalExtI_rtAddCert_fast_err_bd rfl {lt} {rt} (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide)))'
                        if op == 'sub':
                            return f'(Exists.imp (fun _ h => h.1) (evalExtI_rtSubCert_fast_err_bd rfl {lt} {rt} (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide)))'
                        return f'(Exists.imp (fun _ h => h.1) (evalExtI_rtMulCert_fast_err_bd_nn rfl {lt} {rt} (by decide) (by decide) (by unfold Int64Max; decide) (by unfold Int64Max; decide) (by unfold Int64Max; decide)))'
                    if k == 'min': return f'(evalExtI_min_err {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'ite': return f'(evalExtI_iteE_err {_i_err(x["cond"], venv)} {_i_err(x["then"], venv)} {_i_err(x["else"], venv)})'
                    if k == 'unary' and x['op'] == 'not': return f'(evalExtI_notE_err {_i_err(x["arg"], venv)})'
                    if k == 'binop':
                        op = x['op']
                        if op == 'and': return f'(evalExtI_andE_err {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                        if op == 'or': return f'(evalExtI_orE_err {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                        if op in ('eq', 'ne', 'lt', 'le', 'gt', 'ge'):
                            proj = {'eq': '.1', 'ne': '.2.1', 'lt': '.2.2.1', 'le': '.2.2.2.1', 'gt': '.2.2.2.2.1', 'ge': '.2.2.2.2.2'}[op]
                            return f'((evalExtI_cmp_err {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)}){proj})'
                        if op == 'shr' and x['rhs'].get('kind') == 'int': return f'(evalExtI_shr_err {int(x["rhs"]["value"])} {_i_err(x["lhs"], venv)})'
                        if op == 'shl' and x['rhs'].get('kind') == 'int': return f'(evalExtI_shl_err {int(x["rhs"]["value"])} {_i_err(x["lhs"], venv)})'
                        if op == 'bit_or': return f'(evalExtI_bitOr_err {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                        if op == 'add':
                            l_t, l_lo, l_hi = _i_err_bd(x['lhs'], venv)
                            r_t, r_lo, r_hi = _i_err_bd(x['rhs'], venv)
                            return f'(Exists.imp (fun _ h => h.1) (evalExtI_addE_err_bd {l_t} {r_t} (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide)))'
                        if op == 'sub':
                            l_t, l_lo, l_hi = _i_err_bd(x['lhs'], venv)
                            r_t, r_lo, r_hi = _i_err_bd(x['rhs'], venv)
                            return f'(Exists.imp (fun _ h => h.1) (evalExtI_subE_err_bd {l_t} {r_t} (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide)))'
                        if op == 'mul':
                            l_t, l_lo, l_hi = _i_err_bd(x['lhs'], venv)
                            r_t, r_lo, r_hi = _i_err_bd(x['rhs'], venv)
                            return f'(Exists.imp (fun _ h => h.1) (evalExtI_mulE_err_bd_nn {l_t} {r_t} (by decide) (by decide) (by unfold Int64Max; decide) (by unfold Int64Max; decide) (by unfold Int64Max; decide)))'
                    if k == 'bit_and':
                        fn = 'evalExtI_bitAndU32_err' if int(x.get('width', 64)) == 32 else 'evalExtI_bitAndU64_err'
                        return f'({fn} {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'trunc_u': return f'(evalExtI_truncU_err {int(x["modulus"])} {_i_err(x["arg"], venv)})'
                    if k == 'slice_eq': return f'(evalExtI_sliceEq_err {_b_err(x["lhs"], venv)} {_b_err(x["rhs"], venv)})'
                    if k == 'rt_len_cap': return f'(evalExtI_rtLenCap_err _hov_ne {_i_err(x["arg"], venv)})'
                    if k == 'rt_csum':
                        bl = 'evalExtBList_nil_err'
                        for p in reversed(x['parts']):
                            bl = f'(evalExtBList_cons_err {_b_err(p, venv)} {bl})'
                        return f'(evalExtI_rtCsumv_err _hov_ne {bl})'
                    if k == 'fsa_rt_csum': return f'(evalExtI_rtCsum_err _hov_ne {_b_err(x["arg"], venv)})'
                    if k == 'fsa_seq_add': return f'(evalExtI_seqAdd_err {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'fsa_seq_dist': return f'(evalExtI_seqDist_err {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'fsa_seq_lt': return f'(evalExtI_seqLt_err {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'fsa_seq_le': return f'(evalExtI_seqLe_err {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'fsa_seq_comparable': return f'(evalExtI_seqCmp_err {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        inner = _i_err(h['expr'], sub_v)
                        return f'(evalExtI_memo_err {h["memo_slot"]} {inner})' if h.get('memo_slot') is not None else inner
                    raise ValueError(f'Unsupported err int expr: {x}')

                def _b_err_bd(x: dict[str, Any], venv: dict[str, tuple[str, Any]], ok_hyps: list[str] | None = None) -> tuple[str, int]:
                    k = x['kind']
                    if k == 'bytes_empty':
                        return ('(evalExtB_err_bd_lit ([] : Bytes))', 0)
                    if k == 'lit_bytes':
                        ln = int(x['len'])
                        return (f'(evalExtB_err_bd_lit {_lbytes(byte_lits_m[x["name"]][:ln])})', ln)
                    if k == 'bvar':
                        sl_b = int(x['slot'])
                        cap_s = bvar_caps[sl_b]
                        return (f'(evalExtB_err_bd_bvar {sl_b} (hi := {cap_s}) (by (try simp only [{_base_env_rw}]); first | exact hbv_{sl_b}.2 | omega))', cap_s)
                    if k == 'ev_bytes':
                        return (f'(evalExtB_err_bd_evBytes {x["slot"]} (hi := {byte_cap_int}) (by (try simp only [{_base_env_rw}, hargs]); first | omega | (try assumption)))', byte_cap_int)
                    if k == 'var':
                        kv, rv = venv[x['name']]
                        if rv[0] == 'loc':
                            return (f'(evalExtB_err_bd_loc {rv[1]} (hi := {byte_cap_int}) (by (try simp only [{_base_env_rw}]); first | omega | (try assumption)))', byte_cap_int)
                        return _b_err_bd(rv[1], rv[2], ok_hyps)
                    if k == 'rt_slice':
                        return (f'(evalExtB_rtSlice_err_bd _hov_ne {_b_err(x["arg"], venv, ok_hyps)} {_i_err(x["offset"], venv)} {_i_err(x["count"], venv)})', byte_cap_int)
                    if k == 'rt_concat':
                        bl = 'evalExtBList_nil_err'
                        for p in reversed(x['parts']):
                            bl = f'(evalExtBList_cons_err {_b_err(p, venv, ok_hyps)} {bl})'
                        return (f'(evalExtB_concatv_err_bd _hov_ne {bl})', byte_cap_int)
                    if k in ('pack8', 'pack16', 'pack32'):
                        sz = {'pack8': 1, 'pack16': 2, 'pack32': 4}[k]
                        return (f'(evalExtB_err_bd_{k} {_i_err(x["arg"], venv)})', sz)
                    if k == 'ite':
                        tt, th = _b_err_bd(x['then'], venv, ok_hyps)
                        ft, fh = _b_err_bd(x['else'], venv, ok_hyps)
                        mx = max(th, fh)
                        t2 = f'(evalExtB_err_bd_mono {tt} (by decide))' if th < mx else tt
                        f2 = f'(evalExtB_err_bd_mono {ft} (by decide))' if fh < mx else ft
                        return (f'(evalExtB_err_bd_ite {_i_err(x["cond"], venv)} {t2} {f2})', mx)
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        return _b_err_bd(h['expr'], sub_v, ok_hyps)
                    raise ValueError(f'Unsupported err_bd byte expr: {x}')

                def _i_err_bd(x: dict[str, Any], venv: dict[str, tuple[str, Any]]) -> tuple[str, int, int]:
                    k = x['kind']
                    if k == 'int':
                        v = int(x['value'])
                        return (f'(evalExtI_lit_err_bd {_lint(v)})', v, v)
                    if k == 'state_var':
                        sl_ = int(x['slot'])
                        if sl_ in inv_sr_tail and sl_ not in _tail_clobbered_svars:
                            lo_, hi_ = inv_sr_tail[sl_]
                            _bd_p = f'(by (try simp only [{_base_env_rw}, hsv_{sl_}.1]); first | omega | (revert hinv; simp only [Value, decide_eq_true_any, decide_eq_true_eq, ge_iff_le, Bool.and_eq_true, and_assoc, and_imp]; intros; omega))'
                            return (f'(evalExtI_svar_err_bd {sl_} (lo := {lo_}) (hi := {hi_}) {_bd_p})', lo_, hi_)
                        raise ValueError(f'No proven range in overflow tail for state_var {sl_}')
                    if k == 'bytes_len':
                        bt, hi = _b_err_bd(x['arg'], venv)
                        return (f'(evalExtI_bytesLen_err_bd {bt})', 0, hi)
                    if k == 'var':
                        kv, rv = venv[x['name']]
                        if rv[0] == 'loc':
                            return (f'(evalExtI_locInt_err_bd {rv[1]} (lo := 0) (hi := {byte_cap_int}) (by (try simp only [{_base_env_rw}]); first | omega | (constructor <;> (first | omega | (simp only [Int.ofNat_eq_natCast] at *; omega) | (try assumption)))))', 0, byte_cap_int)
                        return _i_err_bd(rv[1], rv[2])
                    if k in ('fsa_rt_at', 'rt_at'):
                        return (f'(evalExtI_rtAt_err_bd _hov_ne {_b_err(x["arg"], venv)} {_i_err(x["offset"], venv)})', 0, 255)
                    if k == 'trunc_u':
                        mod_ = int(x['modulus'])
                        return (f'(evalExtI_truncU_err_bd {mod_} (by decide) {_i_err(x["arg"], venv)})', 0, mod_ - 1)
                    if k == 'bit_and':
                        rt, rlo, rhi = _i_err_bd(x['rhs'], venv)
                        fn = 'evalExtI_bitAndU32_err_bd' if int(x.get('width', 64)) == 32 else 'evalExtI_bitAndU64_err_bd'
                        return (f'({fn} {_i_err(x["lhs"], venv)} {rt} (by decide))', 0, rhi)
                    if k == 'binop' and x['op'] == 'shr' and x['rhs'].get('kind') == 'int':
                        sh = int(x['rhs']['value'])
                        lt, llo, lhi = _i_err_bd(x['lhs'], venv)
                        return (f'(evalExtI_shr_err_bd {sh} {lt} (by decide))', 0, lhi)
                    if k == 'binop' and x['op'] == 'add':
                        lt, llo, lhi = _i_err_bd(x['lhs'], venv)
                        rt, rlo, rhi = _i_err_bd(x['rhs'], venv)
                        return (f'(evalExtI_addE_err_bd {lt} {rt} (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide))', llo + rlo, lhi + rhi)
                    if k == 'binop' and x['op'] == 'sub':
                        lt, llo, lhi = _i_err_bd(x['lhs'], venv)
                        rt, rlo, rhi = _i_err_bd(x['rhs'], venv)
                        return (f'(evalExtI_subE_err_bd {lt} {rt} (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide))', llo - rhi, lhi - rlo)
                    if k == 'binop' and x['op'] == 'mul':
                        lt, llo, lhi = _i_err_bd(x['lhs'], venv)
                        rt, rlo, rhi = _i_err_bd(x['rhs'], venv)
                        return (f'(evalExtI_mulE_err_bd_nn {lt} {rt} (by decide) (by decide) (by unfold Int64Max; decide) (by unfold Int64Max; decide) (by unfold Int64Max; decide))', 0, lhi * rhi)
                    if k == 'rt_arith' and bool(x.get('certified')) and tag != 'strict':
                        op = x['op']
                        lt, llo, lhi = _i_err_bd(x['lhs'], venv)
                        rt, rlo, rhi = _i_err_bd(x['rhs'], venv)
                        if op == 'add':
                            return (f'(evalExtI_rtAddCert_fast_err_bd rfl {lt} {rt} (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide))', llo + rlo, lhi + rhi)
                        if op == 'sub':
                            return (f'(evalExtI_rtSubCert_fast_err_bd rfl {lt} {rt} (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide) (by unfold inI64 Int64Min Int64Max; decide))', llo - rhi, lhi - rlo)
                        if op == 'mul':
                            return (f'(evalExtI_rtMulCert_fast_err_bd_nn rfl {lt} {rt} (by decide) (by decide) (by unfold Int64Max; decide) (by unfold Int64Max; decide) (by unfold Int64Max; decide))', 0, lhi * rhi)
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        return _i_err_bd(h['expr'], sub_v)
                    raise ValueError(f'Unsupported err_bd int expr: {x}')

                def _i_err_nn(x: dict[str, Any], venv: dict[str, tuple[str, Any]], ok_hyps: list[str] | None = None) -> str:
                    k = x['kind']
                    if k == 'int': return f'(evalExtI_lit_err_nn {_lint(x["value"])} (by decide))'
                    if k == 'state_var':
                        _ok_s = (', ' + ', '.join(ok_hyps)) if ok_hyps else ''
                        return f'(evalExtI_svar_err_nn {x["slot"]} (by (try simp only [{_base_env_rw}, fsaMin_eq_min, int_min_def, hsv_{x["slot"]}.1{_ok_s}]); first | omega | (repeat (first | omega | (split <;> omega))) | (revert hinv; simp only [Value, decide_eq_true_any, decide_eq_true_eq, ge_iff_le, Bool.and_eq_true, and_assoc, and_imp]; intros; repeat (first | omega | (split <;> omega)))))'
                    if k == 'ev_i64':
                        return f'(evalExtI_evInt_err_nn {x["slot"]} (by (try simp only [{_base_env_rw}, hargs]); try omega))'
                    if k == 'var':
                        kv, rv = venv[x['name']]
                        if rv[0] == 'loc':
                            return f'(evalExtI_locInt_err_nn {rv[1]} (by simp only [{_base_env_rw}]; assumption))'
                        return _i_err_nn(rv[1], rv[2], ok_hyps)
                    if k == 'bytes_len': return f'(evalExtI_bytesLen_err_nn {_b_err(x["arg"], venv)})'
                    if k in ('fsa_rt_at', 'rt_at'): return f'(evalExtI_rtAt_err_nn _hov_ne {_b_err(x["arg"], venv)} {_i_err(x["offset"], venv)})'
                    if k in ('fsa_rt_u16be', 'rt_u16be'): return f'(evalExtI_rtU16be_err_nn _hov_ne {_b_err(x["arg"], venv)} {_i_err(x["offset"], venv)})'
                    if k in ('fsa_rt_u32be', 'rt_u32be'): return f'(evalExtI_rtU32be_err_nn _hov_ne {_b_err(x["arg"], venv)} {_i_err(x["offset"], venv)})'
                    if k == 'rt_csum':
                        bl = 'evalExtBList_nil_err'
                        for p in reversed(x['parts']): bl = f'(evalExtBList_cons_err {_b_err(p, venv)} {bl})'
                        return f'(evalExtI_rtCsumv_err_nn _hov_ne {bl})'
                    if k == 'fsa_rt_csum': return f'(evalExtI_rtCsum_err_nn _hov_ne {_b_err(x["arg"], venv)})'
                    if k == 'trunc_u': return f'(evalExtI_truncU_err_nn {int(x["modulus"])} {_i_err(x["arg"], venv)})'
                    if k == 'binop' and x['op'] == 'shr' and x['rhs'].get('kind') == 'int': return f'(evalExtI_shr_err_nn {int(x["rhs"]["value"])} {_i_err(x["lhs"], venv)})'
                    if k == 'binop' and x['op'] == 'shl' and x['rhs'].get('kind') == 'int': return f'(evalExtI_shl_err_nn {int(x["rhs"]["value"])} {_i_err(x["lhs"], venv)})'
                    if k == 'binop' and x['op'] == 'bit_or': return f'(evalExtI_bitOr_err_nn {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'bit_and':
                        fn = 'evalExtI_bitAndU32_err_nn' if int(x.get('width', 64)) == 32 else 'evalExtI_bitAndU64_err_nn'
                        return f'({fn} {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'min': return f'(evalExtI_min_err_nn {_i_err_nn(x["lhs"], venv, ok_hyps)} {_i_err_nn(x["rhs"], venv, ok_hyps)})'
                    if k == 'ite': return f'(evalExtI_iteE_err_nn {_i_err(x["cond"], venv)} {_i_err_nn(x["then"], venv, ok_hyps)} {_i_err_nn(x["else"], venv, ok_hyps)})'
                    if k == 'fsa_seq_add': return f'(evalExtI_seqAdd_err_nn {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'fsa_seq_dist': return f'(evalExtI_seqDist_err_nn {_i_err(x["lhs"], venv)} {_i_err(x["rhs"], venv)})'
                    if k == 'rt_arith' and x['op'] == 'add':
                        if not x.get('certified'): return f'(evalExtI_rtAdd_err_nn _hov_ne {_i_err_nn(x["lhs"], venv, ok_hyps)} {_i_err_nn(x["rhs"], venv, ok_hyps)})'
                        if tag == 'strict': return f'(evalExtI_rtAddCert_strict_err_nn rfl _hov_ne {_i_err_nn(x["lhs"], venv, ok_hyps)} {_i_err_nn(x["rhs"], venv, ok_hyps)})'
                    if k == 'rt_arith' and x['op'] == 'mul' and not x.get('certified'):
                        return f'(evalExtI_rtMul_err_nn _hov_ne {_i_err_nn(x["lhs"], venv, ok_hyps)} {_i_err_nn(x["rhs"], venv, ok_hyps)})'
                    if k == 'helper_call':
                        h = helpers_m[x['callee']]
                        sub_v = dict(venv)
                        for pname, aexpr in zip(h['params'], x['args']):
                            if pname in ('m', 'ev', 'rt'): continue
                            is_ba = _tmp_low._is_bytes_expr(aexpr, {kk: (vv[0], '') for kk, vv in venv.items()})
                            sub_v[pname] = ('b' if is_ba else 'i', ('inline', aexpr, dict(venv)))
                        inner = _i_err_nn(h['expr'], sub_v, ok_hyps)
                        return inner
                    if k == 'binop' and x['op'] in ('add', 'sub'):
                        bd_t, bd_lo, bd_hi = _i_err_bd(x, venv)
                        if bd_lo >= 0:
                            return f'(Exists.imp (fun _ h => ⟨h.1, by omega⟩) {bd_t})'
                    return f'(evalExtI_err_nn_of_eq {_i_err(x, venv)} (by intro _v _hv; simp only [evalExtI, {_base_env_rw}] at _hv; try omega))'

                def _collect_err_tail_used_lids(idx_after: int) -> set[int]:
                    used: set[int] = set()
                    def _walk_e(ex: Any, venv: dict[str, tuple[str, Any]]) -> None:
                        if not isinstance(ex, dict): return
                        ek = ex.get('kind', '')
                        if ek == 'var':
                            entry = venv.get(ex.get('name'))
                            if entry:
                                rv = entry[1]
                                if rv[0] == 'loc':
                                    used.add(int(rv[1]))
                                elif rv[0] == 'inline':
                                    _walk_e(rv[1], rv[2])
                            return
                        if ek == 'helper_call':
                            h = helpers_m.get(ex.get('callee'))
                            if h:
                                sub_v = dict(venv)
                                for pname, aexpr in zip(h['params'], ex.get('args', [])):
                                    if pname in ('m', 'ev', 'rt'): continue
                                    _walk_e(aexpr, venv)
                                    sub_v[pname] = ('i', ('inline', aexpr, dict(venv)))
                                _walk_e(h['expr'], sub_v)
                            return
                        for v in ex.values():
                            if isinstance(v, dict): _walk_e(v, venv)
                            elif isinstance(v, list):
                                for it in v:
                                    if isinstance(it, dict): _walk_e(it, venv)
                    for k_u in range(idx_after, len(flat_stmts)):
                        st_u = flat_stmts[k_u]
                        sk_u = st_u[0]
                        if sk_u in ('push_emit', 'cancel_timer', 'zero_svars'):
                            continue
                        if sk_u in ('arm_timer', 'assign_svar', 'assign_bvar', 'let_int', 'let_bytes'):
                            _walk_e(st_u[2], st_u[3])
                        elif sk_u == 'append_bvar':
                            _walk_e(st_u[2], st_u[4])
                    return used

                _tail_clobbered_svars: set[int] = set()
                def _emit_err_tail(idx_start: int, t_ind: str, ok_hyps: list[str] | None = None) -> None:
                    _tail_clobbered_svars.clear()
                    lines.append(f'{t_ind}have _hov_ne : FSA_ERR_OVERFLOW ≠ FSA_OK := by decide')
                    for k_s in range(idx_start, len(flat_stmts)):
                        st = flat_stmts[k_s]
                        sk = st[0]
                        if sk == 'push_emit':
                            lines.append(f'{t_ind}refine evalExtStmts_pushEmit_err_ex _hov_ne ?_')
                        elif sk == 'cancel_timer':
                            lines.append(f'{t_ind}refine evalExtStmts_cancelTimer_ex ?_')
                        elif sk == 'zero_svars':
                            lines.append(f'{t_ind}refine evalExtStmts_zeroSVars_ex ?_')
                        elif sk == 'arm_timer':
                            lines.append(f'{t_ind}refine evalExtStmts_armTimer_err_ex _hov_ne {_i_err(st[2], st[3])} ?_')
                        elif sk == 'assign_svar':
                            lines.append(f'{t_ind}refine evalExtStmts_assignSVar_err_ex {_i_err(st[2], st[3])} (fun _ => ?_)')
                            _tail_clobbered_svars.add(int(st[1]))
                        elif sk == 'assign_bvar':
                            lines.append(f'{t_ind}refine evalExtStmts_assignBVar_err_ex _hov_ne {_b_err(st[2], st[3])} (fun _ => ?_)')
                        elif sk == 'append_bvar':
                            lines.append(f'{t_ind}refine evalExtStmts_appendBVar_err_ex _hov_ne {_b_err(st[2], st[4])} ?_')
                        elif sk == 'let_int':
                            _used_tail = _collect_err_tail_used_lids(k_s + 1)
                            if int(st[1]) not in _used_tail:
                                lines.append(f'{t_ind}refine evalExtStmts_letInt_err_ex {_i_err(st[2], st[3])} (fun _ => ?_)')
                            else:
                                _emitted_li = False
                                try:
                                    _bd_pf, _bd_lo, _bd_hi = _i_err_bd(st[2], st[3])
                                    if 0 <= _bd_lo and _bd_hi <= byte_cap_int:
                                        lines.append(f'{t_ind}refine evalExtStmts_letInt_bd_err_ex {_bd_pf} (fun _ _ _ => ?_)')
                                        _emitted_li = True
                                except Exception:
                                    pass
                                if not _emitted_li:
                                    if st[2].get('kind') == 'state_var':
                                        lines.append(f'{t_ind}refine evalExtStmts_letInt_err_ex {_i_err(st[2], st[3])} (fun _ => ?_)')
                                    else:
                                        try:
                                            _nn_pf = _i_err_nn(st[2], st[3], ok_hyps)
                                            lines.append(f'{t_ind}refine evalExtStmts_letInt_nn_err_ex {_nn_pf} (fun _ _ => ?_)')
                                        except Exception:
                                            lines.append(f'{t_ind}refine evalExtStmts_letInt_err_ex {_i_err(st[2], st[3])} (fun _ => ?_)')
                        elif sk == 'let_bytes':
                            _used_tail = _collect_err_tail_used_lids(k_s + 1)
                            if int(st[1]) not in _used_tail:
                                lines.append(f'{t_ind}refine evalExtStmts_letBytes_err_ex {_b_err(st[2], st[3], ok_hyps)} (fun _ => ?_)')
                            else:
                                _emitted_lb = False
                                try:
                                    _bb_pf, _bb_hi = _b_err_bd(st[2], st[3], ok_hyps)
                                    if _bb_hi <= byte_cap_int:
                                        lines.append(f'{t_ind}refine evalExtStmts_letBytes_bd_err_ex {_bb_pf} (fun _ _ => ?_)')
                                        _emitted_lb = True
                                except Exception:
                                    pass
                                if not _emitted_lb:
                                    lines.append(f'{t_ind}refine evalExtStmts_letBytes_err_ex {_b_err(st[2], st[3], ok_hyps)} (fun _ => ?_)')
                        else:
                            raise ValueError(f'Unsupported err-tail stmt: {sk}')
                    lines.append(f'{t_ind}exact evalExtStmts_nil_ex (Or.inr rfl)')

                # Build the single unified statement-execution theorem `h_stmt_res`
                rel_base_Q = (
                    f'fun m1 em1 e1 => (e1 = FSA_OK ∧ ExtTimedStateRelM {{ m1 with state := {to_st} }} ({{ snap0 with state := Approved.rule_{ri}.target }}) ∧ emitsMatchIR em1 em0)'
                    + (' ∨ e1 = FSA_ERR_OVERFLOW' if has_arm else '')
                )
                if has_arm:
                    q_type = f'∃ m1 em1 e1, evalExtStmts cfg_{tag} cModule_{tag} {c_base} {env_expr_local} [] FSA_OK (cModule_{tag}.actions.getD {aidx} []) = some (m1, em1, e1) ∧ ((e1 = FSA_OK ∧ ExtTimedStateRelM ({{ m1 with state := {to_st} }}) ({{ snap0 with state := Approved.rule_{ri}.target }}) ∧ emitsMatchIR em1 em0) ∨ e1 = FSA_ERR_OVERFLOW)'
                else:
                    q_type = f'∃ m1 em1 e1, evalExtStmts cfg_{tag} cModule_{tag} {c_base} {env_expr_local} [] FSA_OK (cModule_{tag}.actions.getD {aidx} []) = some (m1, em1, e1) ∧ (e1 = FSA_OK ∧ ExtTimedStateRelM ({{ m1 with state := {to_st} }}) ({{ snap0 with state := Approved.rule_{ri}.target }}) ∧ emitsMatchIR em1 em0)'
                lines.append(f'{p_ind}have h_stmt_res : {q_type} := by')
                lines.append(f'{p_ind}  dsimp only [cModule_{tag}, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]')

                rel_leaves = (
                    [f'exact hsv_{ci}.1' for ci in range(num_svars)]
                    + [f'exact hsv_{ci}.2' for ci in range(num_svars)]
                    + [f'exact hbv_{ci}.1' for ci in range(num_bvars)]
                    + [f'exact hbv_{ci}.2' for ci in range(num_bvars)]
                    + [f'(rw [← hsv_{ci}.1]; exact hsv_{ci}.2)' for ci in range(num_svars)]
                    + [f'(rw [← hbv_{ci}.1]; exact hbv_{ci}.2)' for ci in range(num_bvars)]
                )
                tmr_term = 'hrel_b'
                _arm_seen = [0]

                _cur_svars: dict[int, str] = {}
                def _emit_ok_walk(idx_s: int, w_ind: str, cur_tmr: str) -> None:
                    if idx_s == len(flat_stmts):
                        eqs_s = (', ' + ', '.join(bind_eq_hyps)) if bind_eq_hyps else ''
                        lines.append(f'{w_ind}refine evalExtStmts_nil_ex ' + ('(Or.inl ⟨rfl, ?_, ?_⟩)' if has_arm else '⟨rfl, ?_, ?_⟩'))
                        # Close ExtTimedStateRelM
                        lines.append(f'{w_ind}· rw [← hsnap_eq]')
                        lines.append(f'{w_ind}  simp only [Approved.rule_{ri}, {_base_env_rw}, setValue, cancelTimer, {r_ir_simp}Nat.reduceEqDiff, ↓reduceIte{eqs_s}]')
                        lines.append(f'{w_ind}  (try simp only [hargs])')
                        if has_arm:
                            lines.append(f'{w_ind}  repeat (rw [armTimer_ok_of_pos _ _ _ {_arm_pos_tactic}]; (try dsimp only [work, cancelTimer]))')
                        lines.append(f'{w_ind}  (try simp only [decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le])')
                        _tmr_simp = f'{_base_env_rw}, cancelTimer, cToIrTimerM, fsaMin_eq_min, decide_eq_true_eq, ge_iff_le, eq_self, Nat.reduceEqDiff, ↓reduceIte{eqs_s}{", " + val_eq_rws if val_eq_rws else ""}'
                        _tmr_goal_simp = f'cancelTimer, cToIrTimerM, fsaMin_eq_min, decide_eq_true_eq, ge_iff_le, eq_self, Nat.reduceEqDiff, ↓reduceIte{eqs_s}{", " + val_eq_rws if val_eq_rws else ""}'
                        def _tmr_proj_pf(proj: str) -> str:
                            return (
                                f'(by first '
                                f'| ((try simp only [decide_eq_true_eq, ge_iff_le]); exact {cur_tmr}.{proj}) '
                                f'| (have _ht := {cur_tmr}.{proj}; (try simp only [{_tmr_simp}] at _ht); (try simp only [{_tmr_goal_simp}]); exact _ht))'
                            )
                        lines.append(f'{w_ind}  refine ⟨rfl, rfl, hni64, ?_, ?_, {_tmr_proj_pf("2.2.2.2.2.1")}, {_tmr_proj_pf("2.2.2.2.2.2.1")}, {_tmr_proj_pf("2.2.2.2.2.2.2")}⟩')
                        _rng_loc = f'at {" ".join(rng_hyps)} ⊢' if rng_hyps else ''
                        _sv_br_s = ''.join(dict.fromkeys(sv_br_facts))
                        lines.append(f'{w_ind}  · (try (repeat\' (apply And.intro))); all_goals (try dsimp only); all_goals (first | rfl | ' + ' | '.join(rel_leaves) + f' | (simp only [inI64, Int64Min, Int64Max, Nat.reduceEqDiff, Int.reduceEq, eq_self, ↓reduceIte, Int.reduceAdd, Int.reduceSub] at *; omega) | ((try simp only [inI64, Int64Min, Int64Max] at *); (try simp only [Nat.reduceEqDiff, Int.reduceEq, eq_self, ↓reduceIte, Int.reduceAdd, Int.reduceSub, or_true, true_or{eqs_s}{", " + val_eq_rws if val_eq_rws else ""}] {_rng_loc}); (try simp only [Nat.reduceEqDiff, Int.reduceEq, eq_self, ↓reduceIte, Int.reduceAdd, Int.reduceSub, or_true, true_or{eqs_s}{", " + val_eq_rws if val_eq_rws else ""}]); (try simp only [fsaBitAndU32_255_trunc_eq_byteAt3, fsaBitAndU32_255_shr8_trunc_eq_byteAt2, fsaBitAndU32_255_shr16_trunc_eq_byteAt1, fsaBitAndU32_255_shr24_trunc_eq_byteAt0]); (try simp only [byteAt_pack8_0, byteAt_pack16_0, byteAt_pack16_1, byteAt_pack32_0, byteAt_pack32_1, byteAt_pack32_2, byteAt_pack32_3, fsaTruncU_seq32]); {_sv_br_s}first | rfl | trivial | decide | exact Or.inl trivial | exact Or.inr trivial | exact Or.inl rfl | exact Or.inr rfl | exact Or.inl (by omega) | exact Or.inr (by omega) | exact ⟨by omega, by omega⟩ | (exact Int.le_trans (by decide) (ValueOps.checksum_range _).1) | (exact Int.le_trans (ValueOps.checksum_range _).2 (by decide)) | (exact ⟨Int.le_trans (by decide) (ValueOps.checksum_range _).1, Int.le_trans (ValueOps.checksum_range _).2 (by decide)⟩) | (with_reducible apply seqAdd_nonneg) | (with_reducible apply seqAdd_lt_mod) | (with_reducible apply seqDistance_ge_i64) | (with_reducible apply seqDistance_le_i64) | omega | ((try simp only [u32be_range, u16be_range]); first | omega | (constructor <;> omega)) | (constructor <;> (first | omega | ((repeat (first | omega | (have := u32be_range _ _; omega) | (have := u16be_range _ _; omega) | (have := fsa_byteAt_range _ _; omega))); done))) | ((repeat (first | rfl | omega | (split <;> omega))); done) | grind) | (simp; try omega) | assumption)')
                        _sv_bv_rws = ', '.join([f'hsv_{ci}.1' for ci in range(num_svars)] + [f'hbv_{ci}.1' for ci in range(num_bvars)])
                        _sv_bv_suf = (', ' + _sv_bv_rws) if _sv_bv_rws else ''
                        lines.append(f'{w_ind}  · (try (repeat\' (apply And.intro))); all_goals (try dsimp only); all_goals (first | rfl | ' + ' | '.join(rel_leaves) + f' | ((try simp only [equalValue_int_eq, equalValue_oct_eq, int_beq_eq_decide, ge_iff_le, decide_eq_true_eq, decide_eq_false_iff_not, eq_self, Nat.reduceEqDiff, Int.reduceEq, ↓reduceIte{eqs_s}{_sv_bv_suf}{", " + val_eq_rws if val_eq_rws else ""}]); (try simp only [fsaBitAndU32_255_trunc_eq_byteAt3, fsaBitAndU32_255_shr8_trunc_eq_byteAt2, fsaBitAndU32_255_shr16_trunc_eq_byteAt1, fsaBitAndU32_255_shr24_trunc_eq_byteAt0]); (try simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, eq_self, Nat.reduceEqDiff, Int.reduceEq, ↓reduceIte]); first | rfl | omega | ((try simp only [ValueOps.pack8, ValueOps.pack16, ValueOps.pack32, fsaPack8_len, fsaPack16_len, fsaPack32_len, byteAt_pack8_0, byteAt_pack16_0, byteAt_pack16_1, byteAt_pack32_0, byteAt_pack32_1, byteAt_pack32_2, byteAt_pack32_3, List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons, List.length_nil, apply_ite List.length, {byte_slice_len_rws + ', ' if byte_slice_len_rws else ''}fsaSliceSub_len_le_count, byteSlice, List.length_take, List.length_drop, {to_nat_lit_rws}, Nat.sub_zero, equalValue_int_eq, equalValue_oct_eq, int_beq_eq_decide, ge_iff_le, decide_eq_true_eq, decide_eq_false_iff_not, eq_self, Nat.reduceEqDiff, ↓reduceIte{eqs_s}{_sv_bv_suf}{", " + val_eq_rws if val_eq_rws else ""}]); first | rfl | omega | (repeat (first | rfl | omega | (split <;> omega))))) | assumption)')
                        # Close emitsMatchIR
                        _max_ef = max((len(mv.get('fields', {})) for mv in model.get('messages', {}).values()), default=1)
                        _ef_disj = ' ∨ '.join(f'idx = {k}' for k in range(_max_ef))
                        _ef_rcases = ' | '.join('rfl' for _ in range(_max_ef))
                        lines.append(f'{w_ind}· rw [← hem_eq]')
                        lines.append(f'{w_ind}  try simp only [{_base_env_rw}, {r_ir_simp}List.nil_append, List.append_nil, List.cons_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_assoc, TypedIR.eval, TypedIR.getValue, Value, List.drop_zero, Int.reduceAdd, Int.reduceSub, Nat.reduceEqDiff{eqs_s}]')
                        lines.append(f'{w_ind}  try simp only [hargs]')
                        lines.append(f'{w_ind}  try simp only [fsaBitAndU32_255_trunc_eq_byteAt3, fsaBitAndU32_255_shr8_trunc_eq_byteAt2, fsaBitAndU32_255_shr16_trunc_eq_byteAt1, fsaBitAndU32_255_shr24_trunc_eq_byteAt0]')
                        lines.append(f'{w_ind}  repeat\' (first | exact emitsMatchIR_nil | (apply emitsMatchIR_cons; focus (refine ⟨rfl, rfl, fun idx hidx => ?_⟩; dsimp only at hidx ⊢; simp only [List.length_cons, List.length_nil] at hidx; have _h_ef : {_ef_disj} := (by omega); (rcases _h_ef with {_ef_rcases}); all_goals (first | omega | (simp only [{_base_env_rw}, {r_ir_simp}TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons, List.map_nil, fieldMatchesIR, byteSlice, ValueOps.pack8, ValueOps.pack16, ValueOps.pack32, ValueOps.byteMod, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.replicate, List.drop_zero, List.take_take, Nat.min_self, List.length_take, List.length_drop, Fin.ofNat, {to_nat_lit_rws}, Int.ofNat_one, Int.ofNat_eq_natCast, Int.natCast_add, Int.add_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceDiv, Int.reduceMod, Int.reduceToNat, Int.ediv_one, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff, beq_iff_eq, ge_iff_le, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, Decidable.not_not, Int.not_le, Int.not_lt, Bool.not_eq_true\', Bool.not_eq_false{val_eq_suffix}{_sv_bv_suf}{eqs_s}]; (try simp only [{r_ir_simp}TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, ValueOps.pack8, ValueOps.pack16, ValueOps.pack32, ValueOps.byteMod, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.replicate, List.drop_zero, List.take_take, Nat.min_self, List.length_take, List.length_drop, Fin.ofNat, {to_nat_lit_rws}, Int.ofNat_one, Int.ofNat_eq_natCast, Int.natCast_add, Int.add_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceDiv, Int.reduceMod, Int.reduceToNat, Int.ediv_one, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff, beq_iff_eq, ge_iff_le, decide_eq_true_eq, decide_eq_false_iff_not, ↓reduceIte{_sv_bv_suf}]); (try simp only [hargs]); (try simp only [fsaBitAndU32_255_trunc_eq_byteAt3, fsaBitAndU32_255_shr8_trunc_eq_byteAt2, fsaBitAndU32_255_shr16_trunc_eq_byteAt1, fsaBitAndU32_255_shr24_trunc_eq_byteAt0, byteAt_pack8_0, byteAt_pack16_0, byteAt_pack16_1, byteAt_pack32_0, byteAt_pack32_1, byteAt_pack32_2, byteAt_pack32_3, fsaTruncU_seq32]); (try simp only [fsaTruncU_seq32, Int.ofNat_eq_natCast]); (try (first | rfl | exact fsaTruncU_seq32 _ | exact decide_eq_true (by omega) | exact decide_eq_true_iff.symm | omega | (repeat (any_goals (first | rfl | omega | apply Iff.rfl | exact decide_eq_true_iff.symm | apply And.intro | apply fin256_ofNat_congr | apply fin256_mk_congr | apply nat_mod_congr | apply nat_toNat_congr | apply int_mod_congr | apply int_div_congr | apply ite_eq_int_congr | apply int_beq_congr | apply checksum_eq_zero_iff | apply checksum_eq_of_eq | apply list_append_congr | apply list_cons_congr | apply ite_bytes_congr | (constructor <;> (intro _h; first | (have := of_decide_eq_false _h; omega) | (have := of_decide_eq_true _h; omega) | (apply decide_eq_false; omega) | (apply decide_eq_true; omega) | omega)) | (simp only [List.append_cancel_left_eq, List.cons.injEq, List.length_cons, List.length_nil, List.length_take, List.length_drop, List.length_append, Nat.add_assoc, Nat.reduceAdd, Int.add_assoc, Int.reduceAdd, Int.ofNat_eq_natCast, Int.natCast_add, beq_iff_eq, ge_iff_le, decide_eq_true_eq, decide_eq_false_iff_not, eq_self, true_and, and_true])))) | (simp [fieldMatchesIR, byteSlice, ValueOps.pack8, ValueOps.pack16, ValueOps.pack32, ValueOps.byteMod, Fin.ofNat, Int.ofNat_one, Int.ofNat_eq_natCast, Int.natCast_add, beq_iff_eq, ge_iff_le, decide_eq_true_eq, decide_eq_false_iff_not, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.replicate, List.drop_zero, List.take_take, Nat.min_self, List.length_take, List.length_drop, Int.add_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceDiv, Int.reduceMod, Int.reduceToNat, Int.ediv_one, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMod, Nat.reducePow]; try (first | rfl | grind)))))))))')
                        return

                    def _emit_rng_hyp(vname: str, hname: str, expr: dict[str, Any], ind: str, venv_in: dict[str, tuple[str, Any]] | None = None) -> None:
                        sv_br_facts.extend(_collect_br_facts(expr, venv_in))
                        _seen_h = set()
                        while expr.get('kind') == 'helper_call' and expr.get('callee') in helpers_m and expr.get('callee') not in _seen_h:
                            _seen_h.add(expr['callee'])
                            expr = helpers_m[expr['callee']]['expr']
                        ek = expr.get('kind', '')
                        if ek in ('rt_u32be', 'fsa_rt_u32be'):
                            rn = f'_hrng_{vname}'
                            lines.append(f'{ind}have {rn} : 0 ≤ {vname} ∧ {vname} ≤ 4294967295 := by rw [{hname}]; exact u32be_range _ _')
                            rng_hyps.append(rn)
                        elif ek in ('rt_u16be', 'fsa_rt_u16be'):
                            rn = f'_hrng_{vname}'
                            lines.append(f'{ind}have {rn} : 0 ≤ {vname} ∧ {vname} ≤ 65535 := by rw [{hname}]; exact u16be_range _ _')
                            rng_hyps.append(rn)
                        elif ek in ('rt_at', 'fsa_rt_at'):
                            rn = f'_hrng_{vname}'
                            lines.append(f'{ind}have {rn} : 0 ≤ {vname} ∧ {vname} ≤ 255 := by rw [{hname}]; exact fsa_byteAt_range _ _')
                            rng_hyps.append(rn)
                        elif ek == 'trunc_u':
                            mv = int(expr['modulus'])
                            rn = f'_hrng_{vname}'
                            lines.append(f'{ind}have {rn} : 0 ≤ {vname} ∧ {vname} < {mv} := by rw [{hname}]; exact fsaTruncU_range {mv} _ (by decide)')
                            rng_hyps.append(rn)
                        elif ek in ('rt_csum', 'fsa_rt_csum', 'rt_checksum', 'rt_checksum16v', 'fsa_rt_checksum16v'):
                            rn = f'_hrng_{vname}'
                            lines.append(f'{ind}have {rn} : 0 ≤ {vname} ∧ {vname} ≤ 65535 := by rw [{hname}]; exact ValueOps.checksum_range _')
                            rng_hyps.append(rn)

                    st = flat_stmts[idx_s]
                    sk = st[0]
                    if sk == 'let_int':
                        lid, expr, venv = st[1], st[2], st[3]
                        lines.append(f'{w_ind}refine evalExtStmts_letInt_ex {_i_ok(expr, venv, [])} (fun _li_{lid} _hli_{lid} => ?_)')
                        bind_eq_hyps.append(f'_hli_{lid}')
                        _emit_rng_hyp(f'_li_{lid}', f'_hli_{lid}', expr, w_ind, venv)
                        _emit_ok_walk(idx_s + 1, w_ind, cur_tmr)
                    elif sk == 'let_bytes':
                        lid, expr, venv = st[1], st[2], st[3]
                        lines.append(f'{w_ind}refine evalExtStmts_letBytes_ex {_b_ok(expr, venv, [])} (fun _lb_{lid} _hlb_{lid} => ?_)')
                        bind_eq_hyps.append(f'_hlb_{lid}')
                        _lb_ub = _static_bytes_ub(expr, venv)
                        _prev_ub = _bytes_ub_map.get(f'_lb_{lid}')
                        _prev_sym_ub = _bytes_sym_ub_map.get(f'_lb_{lid}')
                        if 0 <= _lb_ub < byte_cap_int:
                            _bytes_ub_map[f'_lb_{lid}'] = _lb_ub
                            _bytes_sym_ub_map.pop(f'_lb_{lid}', None)
                            lines.append(f'{w_ind}have _hlen_t_lb_{lid} : _lb_{lid}.length ≤ {_lb_ub} := {_mk_cap_pf([], only_eqs=[f"_hlb_{lid}"])}')
                            lines.append(f'{w_ind}have _hlen_lb_{lid} : _lb_{lid}.length ≤ {byte_cap_int} := Nat.le_trans _hlen_t_lb_{lid} (by decide)')
                            len_hyps.append(f'_hlen_t_lb_{lid}')
                            len_hyps.append(f'_hlen_lb_{lid}')
                        else:
                            _bytes_ub_map[f'_lb_{lid}'] = byte_cap_int
                            _sym_u = _sym_bytes_ub(expr, venv)
                            if _sym_u is not None and 1 <= len(_sym_u[1]) <= 4:
                                _bytes_sym_ub_map[f'_lb_{lid}'] = _sym_u
                                _sym_rhs = f'{_sym_u[0]} + ' + ' + '.join(_sym_u[1])
                                _s_len_simp = (
                                    f'List.length_append, List.length_cons, List.length_nil, apply_ite List.length, '
                                    f'valueOps_pack8_len, valueOps_pack16_len, valueOps_pack32_len, fsaPack8_len, fsaPack16_len, fsaPack32_len, '
                                    f'List.flatten_cons, List.flatten_nil, byteSlice, List.length_take, List.length_drop, '
                                    f'{to_nat_lit_rws}, int_toNat_lit, Int.toNat_natCast, Nat.sub_zero, Nat.reduceAdd, Nat.add_assoc, '
                                    f'Int.ofNat_eq_natCast, Int.reduceLT, Int.reduceLE, Int.reduceEq, ↓reduceIte'
                                )
                                lines.append(
                                    f'{w_ind}have _hlen_s_lb_{lid} : _lb_{lid}.length ≤ {_sym_rhs} := '
                                    f'(by (try dsimp only [cModule_{tag}]); '
                                    f'(try simp only [{_base_env_rw}, _hlb_{lid}, List.getD_eq_getElem?_getD, Option.getD_some]); '
                                    f'(try simp only [{_s_len_simp}]); '
                                    f'first | omega | (split <;> ((try simp only [{_s_len_simp}]); omega)))'
                                )
                                len_hyps.append(f'_hlen_s_lb_{lid}')
                            lines.append(f'{w_ind}have _hlen_lb_{lid} : _lb_{lid}.length ≤ {byte_cap_int} := {_mk_cap_pf([])}')
                            len_hyps.append(f'_hlen_lb_{lid}')
                        _emit_ok_walk(idx_s + 1, w_ind, cur_tmr)
                        if _prev_ub is None:
                            _bytes_ub_map.pop(f'_lb_{lid}', None)
                        else:
                            _bytes_ub_map[f'_lb_{lid}'] = _prev_ub
                        if _prev_sym_ub is None:
                            _bytes_sym_ub_map.pop(f'_lb_{lid}', None)
                        else:
                            _bytes_sym_ub_map[f'_lb_{lid}'] = _prev_sym_ub
                    elif sk == 'assign_svar':
                        sl, expr, venv = st[1], st[2], st[3]
                        lines.append(f'{w_ind}refine evalExtStmts_assignSVar_ex {_i_ok(expr, venv, [])} (fun _sv_{idx_s} _hsv_{idx_s} => ?_)')
                        bind_eq_hyps.append(f'_hsv_{idx_s}')
                        _emit_rng_hyp(f'_sv_{idx_s}', f'_hsv_{idx_s}', expr, w_ind, venv)
                        _prev_sv = _cur_svars.get(sl)
                        _cur_svars[sl] = f'_sv_{idx_s}'
                        _emit_ok_walk(idx_s + 1, w_ind, cur_tmr)
                        if _prev_sv is None:
                            _cur_svars.pop(sl, None)
                        else:
                            _cur_svars[sl] = _prev_sv
                    elif sk == 'assign_bvar':
                        sl, expr, venv = st[1], st[2], st[3]
                        lines.append(f'{w_ind}refine evalExtStmts_assignBVar_ex {_b_ok(expr, venv, [])} {_mk_cap_pf([])} (fun _bv_{idx_s} _hbv_{idx_s} => ?_)')
                        bind_eq_hyps.append(f'_hbv_{idx_s}')
                        lines.append(f'{w_ind}have _hlen_bv_{idx_s} : _bv_{idx_s}.length ≤ {bvar_caps[sl]} := {_mk_cap_pf([])}')
                        len_hyps.append(f'_hlen_bv_{idx_s}')
                        _emit_ok_walk(idx_s + 1, w_ind, cur_tmr)
                    elif sk == 'append_bvar':
                        sl, expr, mlen, venv = st[1], st[2], st[3], st[4]
                        lines.append(f'{w_ind}refine evalExtStmts_appendBVar_ex {_b_ok(expr, venv, [])} {_mk_cap_pf([])} {_mk_cap_pf([])} {_mk_cap_pf([])} (fun _bv_{idx_s} _hbv_{idx_s} => ?_)')
                        bind_eq_hyps.append(f'_hbv_{idx_s}')
                        lines.append(f'{w_ind}have _hlen_bv_{idx_s} : _bv_{idx_s}.length ≤ {bvar_caps[sl]} := {_mk_cap_pf([])}')
                        len_hyps.append(f'_hlen_bv_{idx_s}')
                        _emit_ok_walk(idx_s + 1, w_ind, cur_tmr)
                    elif sk == 'zero_svars':
                        lines.append(f'{w_ind}refine evalExtStmts_zeroSVars_ex ?_')
                        _saved_sv = dict(_cur_svars)
                        _cur_svars.clear()
                        _emit_ok_walk(idx_s + 1, w_ind, cur_tmr)
                        _cur_svars.update(_saved_sv)
                    elif sk == 'cancel_timer':
                        ti_a = st[1]
                        lines.append(f'{w_ind}refine evalExtStmts_cancelTimer_ex ?_')
                        new_tmr = f'(rel_cancel_timer _ _ {ti_a} {cur_tmr} (by decide))'
                        _emit_ok_walk(idx_s + 1, w_ind, new_tmr)
                    elif sk == 'push_emit':
                        mid, flist = st[1], st[2]
                        ft = 'evalExtFields_nil'
                        for is_b, fexpr, fenv in reversed(flist):
                            if is_b:
                                ft = f'(evalExtFields_cons_b {_b_ok(fexpr, fenv, [])} {ft})'
                            else:
                                ft = f'(evalExtFields_cons_i {_i_ok(fexpr, fenv, [])} {ft})'
                        lines.append(f'{w_ind}refine evalExtStmts_pushEmit_ex {ft} ?_')
                        _emit_ok_walk(idx_s + 1, w_ind, cur_tmr)
                    elif sk == 'arm_timer':
                        ti_a, dexpr, venv = st[1], st[2], st[3]
                        ak = _arm_seen[0]; _arm_seen[0] += 1
                        lines.append(f'{w_ind}have _hdp_{ak} : (0 : Int) < _ := by trivial')
                        lines.pop()
                        d_term = _i_ok(dexpr, venv, [])
                        d_lean = _render_delay_lean(dexpr, _cur_svars)
                        d_is_c = dexpr.get('kind') == 'int'
                        if d_is_c:
                            lines.append(f'{w_ind}have _hd_pos_{ak} : (0 : Int) < {d_lean} := by decide')
                            lines.append(f'{w_ind}have _hd_i64_{ak} : inI64 ({d_lean}) := by unfold inI64 Int64Min Int64Max; decide')
                        else:
                            eqs_d = (', ' + ', '.join(bind_eq_hyps)) if bind_eq_hyps else ''
                            _d_simp = f'{_base_env_rw}, fsaMin_eq_min, int_min_def, ge_iff_le{eqs_d}{", " + val_eq_rws if val_eq_rws else ""}'
                            lines.append(f'{w_ind}have _hd_pos_{ak} : (0 : Int) < {d_lean} := by (try simp only [{_d_simp}]); repeat (first | omega | split)')
                            lines.append(f'{w_ind}have _hd_i64_{ak} : inI64 ({d_lean}) := by unfold inI64 Int64Min Int64Max at *; (try simp only [{_d_simp}]); repeat (first | constructor | omega | split)')
                        lines.append(f'{w_ind}by_cases _hsum_ok_{ak} : inI64 (nowMs + ({d_lean}))')
                        _arm_ok_hyps = list(bind_eq_hyps)
                        lines.append(f'{w_ind}· refine evalExtStmts_armTimer_ok_ex {d_term} (by (try simp only [{_base_env_rw}, decide_eq_true_eq, ge_iff_le]); exact _hd_pos_{ak}) (by (try simp only [{_base_env_rw}, decide_eq_true_eq, ge_iff_le]); exact _hsum_ok_{ak}) ?_')
                        new_tmr = f'(rel_arm_timer _ _ {ti_a} ({d_lean}) {cur_tmr} (by decide) _hd_pos_{ak} _hsum_ok_{ak})'
                        _emit_ok_walk(idx_s + 1, w_ind + '  ', new_tmr)
                        lines.append(f'{w_ind}· refine evalExtStmts_armTimer_ov_ex {d_term} (by (try simp only [{_base_env_rw}, decide_eq_true_eq, ge_iff_le]); exact _hd_pos_{ak}) (by (try simp only [{_base_env_rw}]); exact hni64) (by (try simp only [{_base_env_rw}, decide_eq_true_eq, ge_iff_le]); exact _hd_i64_{ak}) (by (try simp only [{_base_env_rw}, decide_eq_true_eq, ge_iff_le]); exact _hsum_ok_{ak}) ?_')
                        _emit_err_tail(idx_s + 1, w_ind + '  ', _arm_ok_hyps)
                    else:
                        raise ValueError(f'Unsupported flat action stmt: {sk}')

                _emit_ok_walk(0, p_ind + '  ', 'hrel_b')

                # 4. Finish directly from `h_stmt_res`
                lines.append(f'{p_ind}rcases h_stmt_res with ⟨m1, em1, e1, hst_eq, hres_d⟩')
                if has_arm:
                    lines.append(f'{p_ind}rcases hres_d with ⟨rfl, hrel_f, hem_f⟩ | rfl')
                    if check_invs:
                        lines.append(f'{p_ind}· have hinv_f : evalExtInvs cfg_{tag} cModule_{tag}.byteCap {{ m1 with state := {to_st} }} emptyEnv FSA_OK cModule_{tag}.invariants = some (true, FSA_OK) := evalExtInvs_{tag}_of_ir _ _ hinv_post hrel_f')
                        lines.append(f'{p_ind}  exact Or.inl ⟨{{ m1 with state := {to_st} }}, em1, _, evalExtRunAction_ok_check_of_stmts rfl hst_eq rfl hinv_f, ht_ok, hrel_f, hem_f, hsn⟩')
                    else:
                        lines.append(f'{p_ind}· exact Or.inl ⟨{{ m1 with state := {to_st} }}, em1, _, evalExtRunAction_ok_of_stmts rfl hst_eq rfl, ht_ok, hrel_f, hem_f, hsn⟩')
                    lines.append(f'{p_ind}· exact Or.inr ⟨m1, evalExtRunAction_err_of_stmts rfl hst_eq rfl (by decide)⟩')
                else:
                    lines.append(f'{p_ind}rcases hres_d with ⟨rfl, hrel_f, hem_f⟩')
                    if check_invs:
                        lines.append(f'{p_ind}have hinv_f : evalExtInvs cfg_{tag} cModule_{tag}.byteCap {{ m1 with state := {to_st} }} emptyEnv FSA_OK cModule_{tag}.invariants = some (true, FSA_OK) := evalExtInvs_{tag}_of_ir _ _ hinv_post hrel_f')
                        lines.append(f'{p_ind}exact ⟨{{ m1 with state := {to_st} }}, em1, _, evalExtRunAction_ok_check_of_stmts rfl hst_eq rfl hinv_f, ht_ok, hrel_f, hem_f, hsn⟩')
                    else:
                        lines.append(f'{p_ind}exact ⟨{{ m1 with state := {to_st} }}, em1, _, evalExtRunAction_ok_of_stmts rfl hst_eq rfl, ht_ok, hrel_f, hem_f, hsn⟩')

            def _render_delay_lean(d_ast: dict[str, Any], cur_sv: dict[int, str] | None = None) -> str:
                dk = d_ast.get('kind')
                if dk == 'int':
                    return _lint(int(d_ast['value']))
                if dk == 'state_var':
                    sl_d = int(d_ast['slot'])
                    if cur_sv and sl_d in cur_sv:
                        return cur_sv[sl_d]
                    return f'(c.svars {sl_d})'
                if dk == 'ev_i64':
                    return f'v{d_ast["slot"]}'
                if dk == 'min':
                    return f'(min ({_render_delay_lean(d_ast["lhs"], cur_sv)}) ({_render_delay_lean(d_ast["rhs"], cur_sv)}))'
                if dk == 'rt_arith' or (dk == 'binop' and d_ast.get('op') in ('add', 'sub', 'mul')):
                    sym = {'add': '+', 'sub': '-', 'mul': '*'}[d_ast['op']]
                    return f'(({_render_delay_lean(d_ast["lhs"], cur_sv)}) {sym} ({_render_delay_lean(d_ast["rhs"], cur_sv)}))'
                if dk == 'ite':
                    c_ast = d_ast['cond']
                    if c_ast.get('kind') == 'binop' and c_ast.get('op') in ('ge', 'le', 'gt', 'lt', 'eq', 'ne'):
                        csym = {'ge': '≥', 'le': '≤', 'gt': '>', 'lt': '<', 'eq': '=', 'ne': '≠'}[c_ast['op']]
                        c_s = f'({_render_delay_lean(c_ast["lhs"], cur_sv)} {csym} {_render_delay_lean(c_ast["rhs"], cur_sv)})'
                    else:
                        c_s = f'({_render_delay_lean(c_ast, cur_sv)} ≠ 0)'
                    return f'(if {c_s} then {_render_delay_lean(d_ast["then"], cur_sv)} else {_render_delay_lean(d_ast["else"], cur_sv)})'
                if dk == 'helper_call':
                    return _render_delay_lean(pb_m['expr_helpers'][d_ast['callee']]['expr'], cur_sv)
                raise ValueError(f'Unsupported computed timer delay expr: {d_ast}')

            _emit_action_hwk_and_proof(ind)

            lines.append('')
            _add_thm(t_rule)

        # ---- Top-level M3c refinement theorems for mode `tag` ----
        check_invs_m = _macro_int(parsed_by_mode[mode]['build_config']['macros'], f'{pfx_u}_CHECK_INVARIANTS', 0) != 0
        check_conf_m = _macro_int(parsed_by_mode[mode]['build_config']['macros'], f'{pfx_u}_CHECK_CONFLICTS', 0) != 0
        atomic_rb_m = _macro_int(parsed_by_mode[mode]['build_config']['macros'], f'{pfx_u}_ATOMIC_ROLLBACK', 0) != 0
        ext_event_indices = [ei for ei, orig in enumerate(tb_m['event_origin']) if orig == 0]
        se_bkt_m = tb_m['se_bkt']
        bkt_rules_m = tb_m['bkt_rules']
        bkt_off_m = tb_m['bkt_off']
        bkt_len_m = tb_m['bkt_len']
        rule_gidx_m = tb_m['rule_gidx']
        rule_aidx_m = tb_m['rule_aidx']
        rule_to_st_m = tb_m['rule_to_state']
        all_rules_csv = ', '.join(f'Approved.rule_{k}' for k in range(len(rules)))
        hit_lemma = 'evalExtBucketAux_cons_hit_strict' if check_conf_m else 'evalExtBucketAux_cons_hit_fast'
        hcc_val = 'true' if check_conf_m else 'false'
        hrb_val = 'true' if atomic_rb_m else 'false'

        def _emit_bucket_proof(ind_b: str, si: int, ei: int, is_tmr: bool, ti_val: int | None) -> list[str]:
            out_b: list[str] = []
            bid = se_bkt_m[si][ei]
            ev_int = f'(Int.ofNat {ei})'
            exp_int = f'(Int.ofNat {ti_val})' if is_tmr else '(-1)'
            ir_ti_val = c_to_ir_timer[ti_val] if is_tmr else None
            env_e = 'emptyEnv' if is_tmr else '(argsToEnv args)'
            fields_e = 'zeroValues' if is_tmr else 'fields'
            firing_e = f'(some {ir_ti_val})' if is_tmr else 'none'
            out_b.append(f'{ind_b}have hst_lt : c.state < cModule_{tag}.numStates := by rw [hrel.1, hst]; decide')
            out_b.append(f'{ind_b}have hev_ge : ({ev_int} : Int) ≥ 0 := by decide')
            out_b.append(f'{ind_b}have hev_lt : ({ev_int} : Int) < Int.ofNat cModule_{tag}.numEvents := by decide')
            out_b.append(f'{ind_b}have hbid : ((cModule_{tag}.seBkt.getD c.state []).getD ({ev_int} : Int).toNat (-1)) = {bid} := by rw [hrel.1, hst]; decide')
            if bid < 0:
                out_b.extend([
                    f'{ind_b}right; left',
                    f'{ind_b}refine ⟨-1, ?_, ?_⟩',
                    f'{ind_b}· unfold evalExtFireTimed; simp only [hst_lt, hev_ge, hev_lt, and_self, ↓reduceIte, hbid, show ¬((-1 : Int) ≥ 0) by decide]',
                    f'{ind_b}· unfold fire enabled; simp [Approved.model, {all_rules_csv}, hst]',
                ])
                return out_b
            rlist = bkt_rules_m[bkt_off_m[bid]:bkt_off_m[bid] + bkt_len_m[bid]]
            rlist_lean = '[' + ', '.join(str(r) for r in rlist) + ']'
            out_b.append(f'{ind_b}have hbid_ge : ({bid} : Int) ≥ 0 := by decide')
            out_b.append(f'{ind_b}have hrlist : (cModule_{tag}.bktRules.drop (cModule_{tag}.bktOff.getD ({bid} : Int).toNat 0)).take (cModule_{tag}.bktLen.getD ({bid} : Int).toNat 0) = {rlist_lean} := by decide')
            out_b.append(f'{ind_b}have hcc : cfg_{tag}.checkConflicts = {hcc_val} := rfl')
            # Emit guard_eq_ir (or ok_or_ov) bindings for each distinct rule in rlist
            for pos, r in enumerate(rlist):
                gi = rule_gidx_m[r]
                g_is_tmr = any(event_names.index(rules[rk]['event']) in timer_event_to_ti for rk in range(len(rules)) if rule_gidx_m[rk] == gi)
                if gi in guard_ov_set:
                    g_call = (
                        f'guard_{gi}_ok_or_ov_{tag} c s nowMs {env_e} {fields_e} hrel'
                        if g_is_tmr else
                        f'guard_{gi}_ok_or_ov_{tag} c s nowMs args fields hrel hargs'
                    )
                    out_b.append(f'{ind_b}have hgr_raw_{pos} : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {r} 0) = some (TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{r}.guard, FSA_OK) ∨ ∃ b\', evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {r} 0) = some (b\', FSA_ERR_OVERFLOW) := by')
                    out_b.append(f'{ind_b}  rw [show cModule_{tag}.ruleGidx.getD {r} 0 = {gi} by decide]; exact {g_call}')
                else:
                    g_call = (
                        f'guard_{gi}_eq_ir_{tag} c s nowMs {env_e} {fields_e} hrel'
                        if g_is_tmr else
                        f'guard_{gi}_eq_ir_{tag} c s nowMs args fields hrel hargs'
                    )
                    out_b.append(f'{ind_b}have hgr_{pos} : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {r} 0) = some (TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{r}.guard, FSA_OK) := by')
                    out_b.append(f'{ind_b}  rw [show cModule_{tag}.ruleGidx.getD {r} 0 = {gi} by decide]; exact {g_call}')

            def _build_bkt_rest_ex(from_pos: int) -> str:
                if from_pos >= len(rlist):
                    return f'(fun mi\' cnt\' => evalExtBucketAux_nil_err cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_ERR_OVERFLOW mi\' cnt\')'
                r_k = rlist[from_pos]
                gi_k = rule_gidx_m[r_k]
                tail_s = '[' + ', '.join(str(x) for x in rlist[from_pos + 1:]) + ']'
                gex_k = f'(by rw [show cModule_{tag}.ruleGidx.getD {r_k} 0 = {gi_k} by decide]; exact guard_{gi_k}_err_ex_{tag} c nowMs {env_e} FSA_ERR_OVERFLOW (by decide))'
                return f'(fun mi\' cnt\' => evalExtBucketAux_cons_ex cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_ERR_OVERFLOW {r_k} {tail_s} mi\' cnt\' {gex_k} {_build_bkt_rest_ex(from_pos + 1)})'

            def _emit_bkt_err_proof(err_pos: int, p_ind: str, prev_hit_pos: int | None = None) -> None:
                out_b.append(f'{p_ind}have _hbkt_ov_ex : ∃ m2 c2, evalExtBucketAux cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK {rlist_lean} (-1) 0 = some (m2, c2, FSA_ERR_OVERFLOW) := by')
                for op in range(err_pos):
                    if prev_hit_pos is not None and op == prev_hit_pos:
                        out_b.append(f'{p_ind}  rw [evalExtBucketAux_cons_hit_strict _ _ _ _ _ _ _ _ hcc hge_j]')
                    else:
                        out_b.append(f'{p_ind}  rw [evalExtBucketAux_cons_miss _ _ _ _ _ _ _ _ hge_f_{op}]')
                r_err = rlist[err_pos]
                tail_err = '[' + ', '.join(str(x) for x in rlist[err_pos + 1:]) + ']'
                out_b.append(f'{p_ind}  exact evalExtBucketAux_cons_err cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} {r_err} {tail_err} _ _ FSA_ERR_OVERFLOW (by decide) ⟨_gb_{err_pos}, hgov_{err_pos}⟩ {_build_bkt_rest_ex(err_pos + 1)}')
                out_b.append(f'{p_ind}rcases _hbkt_ov_ex with ⟨_m_ov, _c_ov, hbkt_ov⟩')
                out_b.append(f'{p_ind}' + ('right; right; left' if has_byte_cap_m else 'right; right'))
                out_b.append(f'{p_ind}refine ⟨{{ c with nowMs := nowMs }}, -1, ?_⟩')
                out_b.append(f'{p_ind}unfold evalExtFireTimed; simp only [hst_lt, hev_ge, hev_lt, hbid, hbid_ge, hrlist, and_self, ↓reduceIte, bind, Option.bind_some]; rw [hbkt_ov]; simp [FSA_OK, FSA_ERR_OVERFLOW]')

            def _emit_hit(hi_pos: int, p_ind: str) -> None:
                rj = rlist[hi_pos]
                aidx_j = rule_aidx_m[rj]
                to_st_j = rule_to_st_m[rj]
                acts_j = pb_m['run_action']['actions'][aidx_j]
                _, has_arm_j, _ = _action_risks(acts_j, pb_m)
                has_bc_j = any(s['kind'] in ('if_append_bvar', 'append_bvar') for s in acts_j)
                out_b.append(f'{p_ind}have hge_j : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {rj} 0) = some (true, FSA_OK) := by rw [hgr_{hi_pos}, hg_{hi_pos}]')

                def _emit_hit_tail(op_idx: int, t_ind: str) -> None:
                    if op_idx < len(rlist):
                        if op_idx == hi_pos:
                            _emit_hit_tail(op_idx + 1, t_ind)
                            return
                        ro = rlist[op_idx]
                        r_pair_simp = _scoped_ir_simp([f'rule_{rj}', f'rule_{ro}'])
                        if check_conf_m and op_idx > hi_pos and rule_gidx_m[ro] in guard_ov_set:
                            out_b.append(f'{t_ind}rcases hgr_raw_{op_idx} with hgr_{op_idx} | ⟨_gb_{op_idx}, hgov_{op_idx}⟩')
                            out_b.append(f'{t_ind}·')
                            t_ind2 = t_ind + '  '
                            out_b.append(f'{t_ind2}have hgf_{op_idx} : TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{ro}.guard = false := by')
                            out_b.append(f'{t_ind2}  apply Bool.eq_false_iff.mpr; intro hcontra')
                            out_b.append(f'{t_ind2}  have hinv_d := ' + ('hinv_to_facts s hadm.valid' if hinv_extract_ok else 'hadm.valid'))
                            out_b.append(f'{t_ind2}  simp only [Approved.rule_{rj}, Approved.rule_{ro}, {r_pair_simp}TypedMachine.eval, TypedMachine.context, eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge] at hg_{hi_pos} hcontra')
                            out_b.append(f'{t_ind2}  simp only [TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq] at hg_{hi_pos} hcontra')
                            out_b.append(f'{t_ind2}  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, int_beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at hg_{hi_pos} hcontra')
                            if not is_tmr and ev_kinds[ei]:
                                out_b.append(f'{t_ind2}  simp only [argsMatchesIR] at hargs')
                                out_b.extend(_unpack_args_lines(t_ind2 + '  ', ev_kinds[ei], prefix='dv', bprefix='db'))
                                d_ind = t_ind2 + '  ' + '    ' * len(ev_kinds[ei]) + '  '
                                out_b.append(f'{d_ind}try simp only [hargs] at hg_{hi_pos} hcontra')
                                out_b.append(f'{d_ind}try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false, Bool.not_eq_false\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast] at hg_{hi_pos} hcontra hinv_d')
                                out_b.append(f'{d_ind}first | omega | (' + ' '.join(f'(try clear {n});' for n in ['hrel','hadm','hwt','hst_lt','hev_ge','hev_lt','hbid','hbid_ge','hrlist','hcc','hge_j']) + ' ' + ' '.join(f'(try clear hgr_{k}); (try clear hgr_raw_{k}); (try clear hge_f_{k});' for k in range(len(rlist))) + f' (try simp only [List.length_eq_zero_iff] at hg_{hi_pos} hcontra); grind)')
                            else:
                                out_b.append(f'{t_ind2}  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false, Bool.not_eq_false\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast] at hg_{hi_pos} hcontra hinv_d')
                                out_b.append(f'{t_ind2}  first | omega | (' + ' '.join(f'(try clear {n});' for n in ['hrel','hadm','hwt','hst_lt','hev_ge','hev_lt','hbid','hbid_ge','hrlist','hcc','hge_j']) + ' ' + ' '.join(f'(try clear hgr_{k}); (try clear hgr_raw_{k}); (try clear hge_f_{k});' for k in range(len(rlist))) + f' (try simp only [List.length_eq_zero_iff] at hg_{hi_pos} hcontra); grind)')
                            out_b.append(f'{t_ind2}have hge_f_{op_idx} : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {ro} 0) = some (false, FSA_OK) := by rw [hgr_{op_idx}, hgf_{op_idx}]')
                            _emit_hit_tail(op_idx + 1, t_ind2)
                            out_b.append(f'{t_ind}·')
                            _emit_bkt_err_proof(op_idx, t_ind + '  ', prev_hit_pos=hi_pos)
                            return
                        out_b.append(f'{t_ind}have hgf_{op_idx} : TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{ro}.guard = false := by')
                        out_b.append(f'{t_ind}  apply Bool.eq_false_iff.mpr; intro hcontra')
                        if hinv_extract_ok:
                            out_b.append(f'{t_ind}  have hinv_d := hinv_to_facts s hadm.valid')
                        else:
                            out_b.append(f'{t_ind}  have hinv_d := hadm.valid')
                        out_b.append(f'{t_ind}  simp only [Approved.rule_{rj}, Approved.rule_{ro}, {r_pair_simp}TypedMachine.eval, TypedMachine.context, eval_boolAnd, eval_boolOr, eval_boolNot, eval_implies, eval_intLe_as_ge] at hg_{hi_pos} hcontra')
                        out_b.append(f'{t_ind}  simp only [TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq] at hg_{hi_pos} hcontra')
                        out_b.append(f'{t_ind}  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, ge_iff_le, int_beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at hg_{hi_pos} hcontra')
                        if not is_tmr and ev_kinds[ei]:
                            out_b.append(f'{t_ind}  simp only [argsMatchesIR] at hargs')
                            out_b.extend(_unpack_args_lines(t_ind + '  ', ev_kinds[ei], prefix='dv', bprefix='db'))
                            d_ind = t_ind + '  ' + '    ' * len(ev_kinds[ei]) + '  '
                            out_b.append(f'{d_ind}try simp only [hargs] at hg_{hi_pos} hcontra')
                            out_b.append(f'{d_ind}try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false, Bool.not_eq_false\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast] at hg_{hi_pos} hcontra hinv_d')
                            out_b.append(f'{d_ind}first | omega | (' + ' '.join(f'(try clear {n});' for n in ['hrel','hadm','hwt','hst_lt','hev_ge','hev_lt','hbid','hbid_ge','hrlist','hcc','hge_j']) + ' ' + ' '.join(f'(try clear hgr_{k}); (try clear hgr_raw_{k}); (try clear hge_f_{k});' for k in range(len(rlist))) + f' (try simp only [List.length_eq_zero_iff] at hg_{hi_pos} hcontra); grind)')
                        else:
                            out_b.append(f'{t_ind}  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_true\', Bool.not_eq_false, Bool.not_eq_false\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast] at hg_{hi_pos} hcontra hinv_d')
                            out_b.append(f'{t_ind}  first | omega | (' + ' '.join(f'(try clear {n});' for n in ['hrel','hadm','hwt','hst_lt','hev_ge','hev_lt','hbid','hbid_ge','hrlist','hcc','hge_j']) + ' ' + ' '.join(f'(try clear hgr_{k}); (try clear hgr_raw_{k}); (try clear hge_f_{k});' for k in range(len(rlist))) + f' (try simp only [List.length_eq_zero_iff] at hg_{hi_pos} hcontra); grind)')
                        if op_idx < hi_pos or check_conf_m:
                            out_b.append(f'{t_ind}have hge_f_{op_idx} : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {ro} 0) = some (false, FSA_OK) := by rw [hgr_{op_idx}, hgf_{op_idx}]')
                        _emit_hit_tail(op_idx + 1, t_ind)
                        return
                    # Rewrite evalExtBucketAux to hit rule rj
                    out_b.append(f'{t_ind}have hbkt_eq : evalExtBucketAux cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK {rlist_lean} (-1) 0 = some (Int.ofNat {rj}, {1 if check_conf_m else 0}, FSA_OK) := by')
                    if check_conf_m:
                        for op in range(len(rlist)):
                            if op < hi_pos:
                                out_b.append(f'{t_ind}  rw [evalExtBucketAux_cons_miss _ _ _ _ _ _ _ _ hge_f_{op}]')
                            elif op == hi_pos:
                                out_b.append(f'{t_ind}  rw [evalExtBucketAux_cons_hit_strict _ _ _ _ _ _ _ _ hcc hge_j]')
                            else:
                                out_b.append(f'{t_ind}  rw [evalExtBucketAux_cons_miss _ _ _ _ _ _ _ _ hge_f_{op}]')
                        out_b.append(f'{t_ind}  rfl')
                    else:
                        for op in range(hi_pos):
                            out_b.append(f'{t_ind}  rw [evalExtBucketAux_cons_miss _ _ _ _ _ _ _ _ hge_f_{op}]')
                        out_b.append(f'{t_ind}  rw [evalExtBucketAux_cons_hit_fast _ _ _ _ _ _ _ _ hcc hge_j]')
                    # Compute `enabled` = `[Approved.rule_rj]`
                    ev_nat = ev_int.replace('Int.ofNat ', '')
                    out_b.append(f'{t_ind}have hen_eq : enabled Approved.model {{ s with now := nowMs }} {ev_nat} {fields_e} = [Approved.rule_{rj}] := by')
                    out_b.append(f'{t_ind}  have _hg_{hi_pos} := hg_{hi_pos}; rw [hst] at _hg_{hi_pos}; simp only [Approved.rule_{rj}] at _hg_{hi_pos}')
                    for op in range(len(rlist)):
                        if op != hi_pos:
                            out_b.append(f'{t_ind}  have _hgf_{op} := hgf_{op}; rw [hst] at _hgf_{op}; simp only [Approved.rule_{rlist[op]}] at _hgf_{op}')
                    out_b.append(f'{t_ind}  unfold enabled')
                    out_b.append(f'{t_ind}  simp only [Approved.model, List.filter_cons, List.filter_nil, {all_rules_csv}, hst, beq_iff_eq, Nat.beq_eq, beq_self_eq_true, Bool.true_and, Bool.false_and, Nat.reduceEqDiff, decide_true, decide_false, ↓reduceIte, _hg_{hi_pos}' + ''.join(f', _hgf_{op}' for op in range(len(rlist)) if op != hi_pos) + ']')
                    out_b.append(f'{t_ind}  try simp')
                    # Apply rule_{rj}_refines_{tag}
                    r_call = f'rule_{rj}_refines_{tag} c s nowMs ' + ('' if is_tmr else 'args fields ') + 'hrel hadm hst hni64 ' + ('' if is_tmr else 'hargs ') + f'hg_{hi_pos}'
                    exp_simp = f'show ({exp_int} : Int) ≥ 0 by decide, show cModule_{tag}.expiringCancelsActive = true from rfl, show ({exp_int} : Int).toNat = {ti_val} from rfl' if is_tmr else f'show ¬(({exp_int} : Int) ≥ 0) by decide'
                    _fire_head = f'unfold evalExtFireTimed; simp only [hst_lt, hev_ge, hev_lt, hbid, hbid_ge, hrlist, and_self, ↓reduceIte, bind, Option.bind_some]; rw [hbkt_eq]; simp only [hcc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some, show ((Int.ofNat {rj}) < 0) = False by decide, show (Int.ofNat {rj}).toNat = {rj} from rfl, show cModule_{tag}.ruleAidx.getD {rj} 0 = {aidx_j} by decide, show cModule_{tag}.ruleToState.getD {rj} 0 = {to_st_j} by decide, {exp_simp}, decide_true, decide_false, Bool.true_and, Bool.false_and]; rw [hact]; rfl'
                    if has_arm_j and has_bc_j:
                        out_b.append(f'{t_ind}rcases {r_call} with ⟨c\', emits, t, hact, hrr, hr\', hem\', hnow\'⟩ | ⟨c\', hact⟩ | ⟨c\', hact⟩')
                        out_b.append(f'{t_ind}· left')
                        out_b.append(f'{t_ind}  have hft : fire Approved.model {{ s with now := nowMs }} {ev_nat} {fields_e} {firing_e} = .ok t := by unfold fire; rw [hen_eq]; exact hrr')
                        out_b.append(f'{t_ind}  refine ⟨c\', emits, Int.ofNat {rj}, t, ?_, hft, hr\', admitted_of_fire_ok_parts {{ s with now := nowMs }} _ {fields_e} {firing_e} t hadm.state hadm.timers hwt hft, hem\', hnow\'⟩')
                        out_b.append(f'{t_ind}  {_fire_head}')
                        out_b.append(f'{t_ind}· right; right; left')
                        out_b.append(f'{t_ind}  refine ⟨c\', Int.ofNat {rj}, ?_⟩')
                        out_b.append(f'{t_ind}  {_fire_head}')
                        out_b.append(f'{t_ind}· right; right; right')
                        out_b.append(f'{t_ind}  refine ⟨c\', Int.ofNat {rj}, ?_⟩')
                        out_b.append(f'{t_ind}  {_fire_head}')
                    elif has_arm_j:
                        out_b.append(f'{t_ind}rcases {r_call} with ⟨c\', emits, t, hact, hrr, hr\', hem\', hnow\'⟩ | ⟨c\', hact⟩')
                        out_b.append(f'{t_ind}· left')
                        out_b.append(f'{t_ind}  have hft : fire Approved.model {{ s with now := nowMs }} {ev_nat} {fields_e} {firing_e} = .ok t := by unfold fire; rw [hen_eq]; exact hrr')
                        out_b.append(f'{t_ind}  refine ⟨c\', emits, Int.ofNat {rj}, t, ?_, hft, hr\', admitted_of_fire_ok_parts {{ s with now := nowMs }} _ {fields_e} {firing_e} t hadm.state hadm.timers hwt hft, hem\', hnow\'⟩')
                        out_b.append(f'{t_ind}  {_fire_head}')
                        out_b.append(f'{t_ind}· ' + ('right; right; left' if has_byte_cap_m else 'right; right'))
                        out_b.append(f'{t_ind}  refine ⟨c\', Int.ofNat {rj}, ?_⟩')
                        out_b.append(f'{t_ind}  {_fire_head}')
                    elif has_bc_j:
                        out_b.append(f'{t_ind}rcases {r_call} with ⟨c\', emits, t, hact, hrr, hr\', hem\', hnow\'⟩ | ⟨c\', hact⟩')
                        out_b.append(f'{t_ind}· left')
                        out_b.append(f'{t_ind}  have hft : fire Approved.model {{ s with now := nowMs }} {ev_nat} {fields_e} {firing_e} = .ok t := by unfold fire; rw [hen_eq]; exact hrr')
                        out_b.append(f'{t_ind}  refine ⟨c\', emits, Int.ofNat {rj}, t, ?_, hft, hr\', admitted_of_fire_ok_parts {{ s with now := nowMs }} _ {fields_e} {firing_e} t hadm.state hadm.timers hwt hft, hem\', hnow\'⟩')
                        out_b.append(f'{t_ind}  {_fire_head}')
                        out_b.append(f'{t_ind}· right; right; right')
                        out_b.append(f'{t_ind}  refine ⟨c\', Int.ofNat {rj}, ?_⟩')
                        out_b.append(f'{t_ind}  {_fire_head}')
                    else:
                        out_b.append(f'{t_ind}rcases {r_call} with ⟨c\', emits, t, hact, hrr, hr\', hem\', hnow\'⟩')
                        out_b.append(f'{t_ind}left')
                        out_b.append(f'{t_ind}have hft : fire Approved.model {{ s with now := nowMs }} {ev_nat} {fields_e} {firing_e} = .ok t := by unfold fire; rw [hen_eq]; exact hrr')
                        out_b.append(f'{t_ind}refine ⟨c\', emits, Int.ofNat {rj}, t, ?_, hft, hr\', admitted_of_fire_ok_parts {{ s with now := nowMs }} _ {fields_e} {firing_e} t hadm.state hadm.timers hwt hft, hem\', hnow\'⟩')
                        out_b.append(f'{t_ind}{_fire_head}')

                _emit_hit_tail(0, p_ind)

            def _emit_chain(pos: int, p_ind: str) -> None:
                if pos == len(rlist):
                    # All guards false -> uncovered!
                    out_b.append(f'{p_ind}have hbkt_eq : evalExtBucketAux cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK {rlist_lean} (-1) 0 = some (-1, 0, FSA_OK) := by')
                    for op, ro in enumerate(rlist):
                        out_b.append(f'{p_ind}  have hgf_{op} : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {ro} 0) = some (false, FSA_OK) := by rw [hgr_{op}, hg_f_{op}]')
                    for op in range(len(rlist)):
                        out_b.append(f'{p_ind}  rw [evalExtBucketAux_cons_miss _ _ _ _ _ _ _ _ hgf_{op}]')
                    out_b.append(f'{p_ind}  rfl')
                    out_b.append(f'{p_ind}right; left; refine ⟨-1, ?_, ?_⟩')
                    out_b.append(f'{p_ind}· unfold evalExtFireTimed; simp only [hst_lt, hev_ge, hev_lt, hbid, hbid_ge, hrlist, and_self, ↓reduceIte, bind, Option.bind_some]; rw [hbkt_eq]; simp only [hcc, FSA_OK, FSA_ERR_UNCOVERED, bne_self_eq_false, Bool.false_eq_true, show ((0 : Int) != 1) = true by decide, show ((0 : Int) != 0) = false by decide, show ((-1 : Int) < 0) = true by decide, ↓reduceIte, bind, Option.bind_some]')
                    out_b.append(f'{p_ind}· unfold fire enabled')
                    for op, ro in enumerate(rlist):
                        out_b.append(f'{p_ind}  have _hgf_{op} := hg_f_{op}; rw [hst] at _hgf_{op}; simp only [Approved.rule_{ro}] at _hgf_{op}')
                    out_b.append(f'{p_ind}  simp only [Approved.model, List.filter_cons, List.filter_nil, {all_rules_csv}, hst, beq_iff_eq, Nat.beq_eq, beq_self_eq_true, Bool.true_and, Bool.false_and, Nat.reduceEqDiff, decide_true, decide_false, ↓reduceIte' + ''.join(f', _hgf_{op}' for op in range(len(rlist))) + ']')
                    out_b.append(f'{p_ind}  try simp')
                    return
                rp = rlist[pos]
                if rule_gidx_m[rp] in guard_ov_set:
                    out_b.append(f'{p_ind}rcases hgr_raw_{pos} with hgr_{pos} | ⟨_gb_{pos}, hgov_{pos}⟩')
                    out_b.append(f'{p_ind}·')
                    p_ind2 = p_ind + '  '
                    out_b.append(f'{p_ind2}by_cases hg_{pos} : TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{rp}.guard = true')
                    out_b.append(f'{p_ind2}·')
                    _emit_hit(pos, p_ind2 + '  ')
                    out_b.append(f'{p_ind2}· have hg_f_{pos} : TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{rp}.guard = false := Bool.eq_false_iff.mpr hg_{pos}')
                    out_b.append(f'{p_ind2}  have hge_f_{pos} : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {rp} 0) = some (false, FSA_OK) := by rw [hgr_{pos}, hg_f_{pos}]')
                    _emit_chain(pos + 1, p_ind2 + '  ')
                    out_b.append(f'{p_ind}·')
                    _emit_bkt_err_proof(pos, p_ind + '  ')
                    return
                out_b.append(f'{p_ind}by_cases hg_{pos} : TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{rp}.guard = true')
                out_b.append(f'{p_ind}·')
                _emit_hit(pos, p_ind + '  ')
                out_b.append(f'{p_ind}· have hg_f_{pos} : TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{rp}.guard = false := Bool.eq_false_iff.mpr hg_{pos}')
                out_b.append(f'{p_ind}  have hge_f_{pos} : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {rp} 0) = some (false, FSA_OK) := by rw [hgr_{pos}, hg_f_{pos}]')
                _emit_chain(pos + 1, p_ind + '  ')

            _emit_chain(0, ind_b)
            return out_b

        # 1. fire_refines_ext_{tag}
        t_fext = f'fire_refines_ext_{tag}'
        lines.extend([
            f'theorem {t_fext} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
            f'    (ev : Nat) (args : List CExtVal) (fields : TypedIR.Values)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 nowMs)',
            f'    (hwt : FormalSpecAgent.TimerRank.WellTimed {{ s with now := nowMs }})',
            f'    (hev : ev ∈ Approved.model.externalEvents)',
            f'    (hargs : argsMatchesIR ev args fields) :',
            f'    (∃ c\' emits ruleIdx t,',
            f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} (argsToEnv args) (Int.ofNat ev) (-1) FSA_OK = some (true, c\', emits, ruleIdx, FSA_OK) ∧',
            f'      fire Approved.model {{ s with now := nowMs }} ev fields none = .ok t ∧',
            f'      ExtTimedStateRelM c\' t.after ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers t.after ∧',
            f'      emitsMatchIR emits t.emitted ∧ t.after.now = nowMs) ∨',
            f'    (∃ ruleIdx,',
            f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} (argsToEnv args) (Int.ofNat ev) (-1) FSA_OK = some (false, {{ c with nowMs := nowMs }}, [], ruleIdx, FSA_ERR_UNCOVERED) ∧',
            f'      fire Approved.model {{ s with now := nowMs }} ev fields none = .error .uncovered) ∨',
            f'    (∃ c\' ruleIdx,',
            f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} (argsToEnv args) (Int.ofNat ev) (-1) FSA_OK = some (false, c\', [], ruleIdx, FSA_ERR_OVERFLOW))' + (' ∨' if has_byte_cap_m else ' := by'),
            *([f'    (∃ c\' ruleIdx,',
               f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} (argsToEnv args) (Int.ofNat ev) (-1) FSA_OK = some (false, c\', [], ruleIdx, FSA_ERR_BYTE_CAP)) := by'] if has_byte_cap_m else []),
            f'  have hst_mem := hadm.state',
            f'  simp only [Approved.declaredStates, List.mem_cons, List.not_mem_nil, or_false] at hst_mem',
            f'  simp only [Approved.model, List.mem_cons, List.not_mem_nil, or_false] at hev',
            f'  rcases hst_mem with ' + ' | '.join('hst' for _ in range(num_states)),
        ])
        for si in range(num_states):
            lines.append(f'  · rcases hev with ' + ' | '.join('hev_eq' for _ in ext_event_indices))
            for ei in ext_event_indices:
                lines.append(f'    · subst hev_eq')
                lines.extend(_emit_bucket_proof('      ', si, ei, False, None))
        lines.append('')
        _add_thm(t_fext)

        # 2. fire_refines_tmr_{tag}
        t_ftmr = f'fire_refines_tmr_{tag}'
        lines.extend([
            f'theorem {t_ftmr} (c : CExtMachine) (s : Snapshot) (nowMs : Int) (ci : Nat)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 nowMs)',
            f'    (hwt : FormalSpecAgent.TimerRank.WellTimed (cancelTimer {{ s with now := nowMs }} (cToIrTimerM ci)))',
            f'    (hci : ci < {num_timers}) :',
            f'    (∃ c\' emits ruleIdx t,',
            f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} emptyEnv (Int.ofNat (Approved.model.timerEvents (cToIrTimerM ci))) (Int.ofNat ci) FSA_OK = some (true, c\', emits, ruleIdx, FSA_OK) ∧',
            f'      fire Approved.model {{ s with now := nowMs }} (Approved.model.timerEvents (cToIrTimerM ci)) zeroValues (some (cToIrTimerM ci)) = .ok t ∧',
            f'      ExtTimedStateRelM c\' t.after ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers t.after ∧',
            f'      emitsMatchIR emits t.emitted ∧ t.after.now = nowMs) ∨',
            f'    (∃ ruleIdx,',
            f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} emptyEnv (Int.ofNat (Approved.model.timerEvents (cToIrTimerM ci))) (Int.ofNat ci) FSA_OK = some (false, {{ c with nowMs := nowMs }}, [], ruleIdx, FSA_ERR_UNCOVERED) ∧',
            f'      fire Approved.model {{ s with now := nowMs }} (Approved.model.timerEvents (cToIrTimerM ci)) zeroValues (some (cToIrTimerM ci)) = .error .uncovered) ∨',
            f'    (∃ c\' ruleIdx,',
            f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} emptyEnv (Int.ofNat (Approved.model.timerEvents (cToIrTimerM ci))) (Int.ofNat ci) FSA_OK = some (false, c\', [], ruleIdx, FSA_ERR_OVERFLOW))' + (' ∨' if has_byte_cap_m else ' := by'),
            *([f'    (∃ c\' ruleIdx,',
               f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} emptyEnv (Int.ofNat (Approved.model.timerEvents (cToIrTimerM ci))) (Int.ofNat ci) FSA_OK = some (false, c\', [], ruleIdx, FSA_ERR_BYTE_CAP)) := by'] if has_byte_cap_m else []),
            f'  have hst_mem := hadm.state',
            f'  simp only [Approved.declaredStates, List.mem_cons, List.not_mem_nil, or_false] at hst_mem',
        ])
        if num_timers == 0:
            lines.append(f'  omega')
        else:
            lines.extend([
                f'  have hci_c : ' + ' ∨ '.join(f'ci = {k}' for k in range(num_timers)) + ' := by omega',
                f'  rcases hst_mem with ' + ' | '.join('hst' for _ in range(num_states)),
            ])
            for si in range(num_states):
                lines.append(f'  · rcases hci_c with ' + ' | '.join('rfl' for _ in range(num_timers)))
                for ci_k in range(num_timers):
                    ei_t = timer_events[ci_k]
                    ir_k = c_to_ir_timer[ci_k]
                    lines.append(f'    · have hc2i_k : cToIrTimerM {ci_k} = {ir_k} := rfl')
                    lines.append(f'      have htev_k : Approved.model.timerEvents {ir_k} = {ei_t} := rfl')
                    lines.append(f'      rw [hc2i_k, htev_k]')
                    lines.append(f'      rw [hc2i_k] at hwt')
                    lines.extend(_emit_bucket_proof('      ', si, ei_t, True, ci_k))
        lines.append('')
        _add_thm(t_ftmr)

        # 3. advance_one_refines_{tag}
        t_aone = f'advance_one_refines_{tag}'
        lines.extend([
            f'theorem {t_aone} (c : CExtMachine) (s : Snapshot) (atMs : Int)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 atMs)',
            f'    (hle : s.now ≤ atMs) :',
            f'    (nextTimer s = none ∧',
            f'      evalExtAdvanceOne cfg_{tag} cModule_{tag} c atMs = some (0, {{ c with nowMs := atMs }}, [], -1, FSA_OK) ∧',
            f'      ExtTimedStateRelM {{ c with nowMs := atMs }} {{ s with now := atMs }}) ∨',
            f'    (∃ te, nextTimer s = some te ∧ atMs < te.due ∧',
            f'      evalExtAdvanceOne cfg_{tag} cModule_{tag} c atMs = some (0, {{ c with nowMs := atMs }}, [], -1, FSA_OK) ∧',
            f'      ExtTimedStateRelM {{ c with nowMs := atMs }} {{ s with now := atMs }}) ∨',
            f'    (∃ te c\' emits ruleIdx t, nextTimer s = some te ∧ te.due ≤ atMs ∧',
            f'      evalExtAdvanceOne cfg_{tag} cModule_{tag} c atMs = some (1, c\', emits, ruleIdx, FSA_OK) ∧',
            f'      stepTimer Approved.model s te.due = .ok t ∧',
            f'      ExtTimedStateRelM c\' t.after ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers t.after ∧',
            f'      emitsMatchIR emits t.emitted ∧ t.after.now = te.due) ∨',
            f'    (∃ te ruleIdx, nextTimer s = some te ∧ te.due ≤ atMs ∧',
            f'      evalExtAdvanceOne cfg_{tag} cModule_{tag} c atMs = some (-1, {{ c with nowMs := te.due }}, [], ruleIdx, FSA_ERR_UNCOVERED) ∧',
            f'      stepTimer Approved.model s te.due = .error .uncovered) ∨',
            f'    (∃ te c\' ruleIdx, nextTimer s = some te ∧ te.due ≤ atMs ∧',
            f'      evalExtAdvanceOne cfg_{tag} cModule_{tag} c atMs = some (-1, c\', [], ruleIdx, FSA_ERR_OVERFLOW))' + (' ∨' if has_byte_cap_m else ' := by'),
            *([f'    (∃ te c\' ruleIdx, nextTimer s = some te ∧ te.due ≤ atMs ∧',
               f'      evalExtAdvanceOne cfg_{tag} cModule_{tag} c atMs = some (-1, c\', [], ruleIdx, FSA_ERR_BYTE_CAP)) := by'] if has_byte_cap_m else []),
            f'  have hnotlt : ¬ atMs < c.nowMs := by rw [hrel.2.1]; omega',
            f'  have hpick := {t_pick} c s hrel',
            f'  have hdue_s : cModule_{tag}.dueGtStrict = true := rfl',
            f'  cases hn : nextTimer s with',
            f'  | none =>',
            f'    left; rw [hn] at hpick',
            f'    exact ⟨rfl, by unfold evalExtAdvanceOne; simp [hnotlt, hpick, FSA_OK], rel_set_now c s atMs hrel hni64⟩',
            f'  | some te =>',
            f'    rw [hn] at hpick; dsimp only at hpick',
            f'    rcases nextTimer_optimal s te hn with ⟨hmem, hopt⟩',
            f'    have hte_r := hrel.2.2.2.2.2.2.1 te hmem',
            f'    have hti_lt : te.timer < {num_timers} := hte_r.1',
            f'    have hbij := timer_bij2 te.timer hti_lt',
            f'    have hci_lt : irToCTimerM te.timer < {num_timers} := hbij.1',
            f'    have hnotneg : ¬ (Int.ofNat (irToCTimerM te.timer) < 0) := by change ¬((irToCTimerM te.timer : Int) < 0); omega',
            f'    have htoNat : (Int.ofNat (irToCTimerM te.timer)).toNat = irToCTimerM te.timer := rfl',
            f'    by_cases hdue : te.due ≤ atMs',
            f'    · have hnotgt : ¬ c.due (irToCTimerM te.timer) > atMs := by rw [hpick.2]; omega',
            f'      have htev_eq : cModule_{tag}.timerEvents.getD (irToCTimerM te.timer) 0 = Approved.model.timerEvents te.timer := by have h := {t_tev} (irToCTimerM te.timer) hci_lt; rwa [hbij.2] at h',
            f'      have hge_now : s.now ≤ te.due := (FormalSpecAgent.TimerRank.wellTimed_iff s).mp hadm.timed te hmem',
            f'      have hwt_c : FormalSpecAgent.TimerRank.WellTimed (cancelTimer {{ s with now := te.due }} (cToIrTimerM (irToCTimerM te.timer))) := by',
            f'        rw [hbij.2]; apply (FormalSpecAgent.TimerRank.wellTimed_iff _).mpr',
            f'        intro e he; rcases hopt e (List.mem_filter.mp he).1 with h | ⟨h, _⟩ <;> (dsimp only [cancelTimer]; omega)',
            f'      have hft := {t_ftmr} c s te.due (irToCTimerM te.timer) hrel hadm (hpick.2 ▸ hte_r.2.2.2) hwt_c hci_lt',
            f'      rw [hbij.2] at hft',
            f'      rcases hft with ⟨c\', emits, ruleIdx, t, hf_c, hf_ir, hr\', ha\', hem\', hnow\'⟩ | ⟨ruleIdx, hf_c, hf_ir⟩ | ⟨c\', ruleIdx, hf_c⟩' + (' | ⟨c\', ruleIdx, hf_c⟩' if has_byte_cap_m else ''),
            f'      · right; right; left',
            f'        refine ⟨te, c\', emits, ruleIdx, t, rfl, hdue, ?_, ?_, hr\', ha\', hem\', hnow\'⟩',
            f'        · unfold evalExtAdvanceOne; simp only [hnotlt, hpick.1, hdue_s, htoNat, hnotgt, hnotneg, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, htev_eq, hpick.2, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, hdue]',
            f'        · unfold stepTimer; simp [show ¬ te.due < s.now by omega, hn, hf_ir]',
            f'      · right; right; right; left',
            f'        refine ⟨te, ruleIdx, rfl, hdue, ?_, ?_⟩',
            f'        · unfold evalExtAdvanceOne; simp only [hnotlt, hpick.1, hdue_s, htoNat, hnotgt, hnotneg, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, htev_eq, hpick.2, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, FSA_ERR_UNCOVERED, hdue]',
            f'        · unfold stepTimer; simp [show ¬ te.due < s.now by omega, hn, hf_ir]',
            f'      · ' + ('right; right; right; right; left' if has_byte_cap_m else 'right; right; right; right'),
            f'        refine ⟨te, c\', ruleIdx, rfl, hdue, ?_⟩',
            f'        unfold evalExtAdvanceOne; simp only [hnotlt, hpick.1, hdue_s, htoNat, hnotgt, hnotneg, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, htev_eq, hpick.2, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, FSA_ERR_OVERFLOW, hdue]',
            *([f'      · right; right; right; right; right',
               f'        refine ⟨te, c\', ruleIdx, rfl, hdue, ?_⟩',
               f'        unfold evalExtAdvanceOne; simp only [hnotlt, hpick.1, hdue_s, htoNat, hnotgt, hnotneg, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, htev_eq, hpick.2, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, FSA_ERR_BYTE_CAP, hdue]'] if has_byte_cap_m else []),
            f'    · right; left',
            f'      have hgt : c.due (irToCTimerM te.timer) > atMs := by rw [hpick.2]; omega',
            f'      refine ⟨te, rfl, by omega, ?_, rel_set_now c s atMs hrel hni64⟩',
            f'      unfold evalExtAdvanceOne; simp only [hnotlt, hpick.1, hdue_s, htoNat, hgt, hnotneg, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, ↓reduceIte, FSA_OK]',
            '',
        ])
        _add_thm(t_aone)

        # 4. tick_one_ws_refines_{tag}
        t_tick1 = f'tick_one_ws_refines_{tag}'
        lines.extend([
            f'theorem {t_tick1} (c : CExtMachine) (s : Snapshot) (upToMs : Int)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 upToMs)',
            f'    (hle : s.now ≤ upToMs) :',
            f'    (nextTimer s = none ∧',
            f'      evalExtTickOneWsTimed cfg_{tag} cModule_{tag} c upToMs = some (0, {{ c with nowMs := upToMs }}, [], -1) ∧',
            f'      ExtTimedStateRelM {{ c with nowMs := upToMs }} {{ s with now := upToMs }}) ∨',
            f'    (∃ te, nextTimer s = some te ∧ upToMs < te.due ∧',
            f'      evalExtTickOneWsTimed cfg_{tag} cModule_{tag} c upToMs = some (0, {{ c with nowMs := upToMs }}, [], -1) ∧',
            f'      ExtTimedStateRelM {{ c with nowMs := upToMs }} {{ s with now := upToMs }}) ∨',
            f'    (∃ te c\' emits ruleIdx t, nextTimer s = some te ∧ te.due ≤ upToMs ∧',
            f'      evalExtTickOneWsTimed cfg_{tag} cModule_{tag} c upToMs = some (1, c\', emits, ruleIdx) ∧',
            f'      stepTimer Approved.model s te.due = .ok t ∧',
            f'      ExtTimedStateRelM c\' t.after ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers t.after ∧',
            f'      emitsMatchIR emits t.emitted ∧ t.after.now = te.due) ∨',
            f'    (∃ te ruleIdx, nextTimer s = some te ∧ te.due ≤ upToMs ∧',
            f'      evalExtTickOneWsTimed cfg_{tag} cModule_{tag} c upToMs = some (-FSA_ERR_UNCOVERED, {"c" if atomic_rb_m else "{ c with nowMs := te.due }"}, [], ruleIdx) ∧',
            f'      stepTimer Approved.model s te.due = .error .uncovered) ∨',
            f'    (∃ te, ∃ (_ : CExtMachine), ∃ ruleIdx, nextTimer s = some te ∧ te.due ≤ upToMs ∧' if atomic_rb_m else f'    (∃ te c\' ruleIdx, nextTimer s = some te ∧ te.due ≤ upToMs ∧',
            f'      evalExtTickOneWsTimed cfg_{tag} cModule_{tag} c upToMs = some (-FSA_ERR_OVERFLOW, {"c" if atomic_rb_m else "c\'"}, [], ruleIdx))' + (' ∨' if has_byte_cap_m else ' := by'),
            *([f'    (∃ te, ∃ (_ : CExtMachine), ∃ ruleIdx, nextTimer s = some te ∧ te.due ≤ upToMs ∧' if atomic_rb_m else f'    (∃ te c\' ruleIdx, nextTimer s = some te ∧ te.due ≤ upToMs ∧',
               f'      evalExtTickOneWsTimed cfg_{tag} cModule_{tag} c upToMs = some (-FSA_ERR_BYTE_CAP, {"c" if atomic_rb_m else "c\'"}, [], ruleIdx)) := by'] if has_byte_cap_m else []),
            f'  rcases {t_aone} c s upToMs hrel hadm hni64 hle with H | H | H | ⟨te, r, hn, hd, ha, hs⟩ | ⟨te, c\', r, hn, hd, ha⟩' + (' | ⟨te, c\', r, hn, hd, ha⟩' if has_byte_cap_m else ''),
            f'  · left; rcases H with ⟨h1, h2, h3⟩; exact ⟨h1, by unfold evalExtTickOneWsTimed; simp [h2], h3⟩',
            f'  · right; left; rcases H with ⟨te, h1, h2, h3, h4⟩; exact ⟨te, h1, h2, by unfold evalExtTickOneWsTimed; simp [h3], h4⟩',
            f'  · right; right; left; rcases H with ⟨te, c\', em, r, t, h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨te, c\', em, r, t, h1, h2, by unfold evalExtTickOneWsTimed; simp [h3], h4, h5, h6, h7, h8⟩',
            f'  · right; right; right; left; exact ⟨te, r, hn, hd, by unfold evalExtTickOneWsTimed; simp [ha, show cfg_{tag}.atomicRollback = {hrb_val} from rfl, FSA_ERR_UNCOVERED, FSA_OK], hs⟩',
            f'  · ' + ('right; right; right; right; left' if has_byte_cap_m else 'right; right; right; right') + f'; exact ⟨te, c\', r, hn, hd, by unfold evalExtTickOneWsTimed; simp [ha, show cfg_{tag}.atomicRollback = {hrb_val} from rfl, FSA_ERR_OVERFLOW, FSA_OK]⟩',
            *([f'  · right; right; right; right; right; exact ⟨te, c\', r, hn, hd, by unfold evalExtTickOneWsTimed; simp [ha, show cfg_{tag}.atomicRollback = {hrb_val} from rfl, FSA_ERR_BYTE_CAP, FSA_OK]⟩'] if has_byte_cap_m else []),
            '',
        ])
        _add_thm(t_tick1)

        # 5. advanceAux_refines_{tag}
        t_aaux = f'advanceAux_refines_{tag}'
        lines.extend([
            f'theorem {t_aaux} (fuel : Nat) (c : CExtMachine) (s : Snapshot) (atMs : Int)',
            f'    (cEm : List CEmit) (iEm : List TypedMachine.Message)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 atMs)',
            f'    (hnonneg : 0 ≤ s.now)',
            f'    (hle : s.now ≤ atMs)',
            f'    (hem : emitsMatchIR cEm iEm) :',
            f'    (∃ c\' b cEm\',',
            f'      evalExtAdvanceAux cfg_{tag} cModule_{tag} c atMs cEm fuel = some (true, c\', cEm\', FSA_OK) ∧',
            f'      BatchMachine.advanceAux Approved.model s atMs hadm.timed hle = .ok b ∧',
            f'      ExtTimedStateRelM c\' b.after ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers b.after ∧',
            f'      b.after.now = atMs ∧',
            f'      (∀ te ∈ b.after.timers, atMs < te.due) ∧',
            f'      emitsMatchIR cEm\' (iEm ++ b.trace.flatMap Transition.emitted)) ∨',
            f'    (∃ c\' cEm\' err,',
            f'      evalExtAdvanceAux cfg_{tag} cModule_{tag} c atMs cEm fuel = some (false, c\', cEm\', err) ∧',
            f'      (err = FSA_ERR_TIMER_STEPS ∨ err = FSA_ERR_UNCOVERED ∨ err = FSA_ERR_OVERFLOW' + (' ∨ err = FSA_ERR_BYTE_CAP' if has_byte_cap_m else '') + ')) := by',
            f'  induction fuel generalizing c s cEm iEm with',
            f'  | zero =>',
            f'    have hnd := {t_ndue} c s hrel',
            f'    cases hn : nextTimer s with',
            f'    | none =>',
            f'      rw [hn] at hnd',
            f'      left',
            f'      have hnil := nextTimer_none_imp_nil s hn',
            f'      refine ⟨{{ c with nowMs := atMs }}, {{ after := {{ s with now := atMs }}, trace := [] }}, cEm, ?_, ?_, rel_set_now c s atMs hrel hni64, ?_, rfl, by intro te hte; simp [hnil] at hte, by simpa using hem⟩',
            f'      · rcases {t_aone} c s atMs hrel hadm hni64 hle with ⟨_, ha1, _⟩ | ⟨_, hne, _⟩ | ⟨_, _, _, _, _, hne, _⟩ | ⟨_, _, hne, _⟩ | ⟨_, _, _, hne, _⟩' + (' | ⟨_, _, _, hne, _⟩' if has_byte_cap_m else ''),
            f'        · simp [evalExtAdvanceAux, hnd, ha1, FSA_OK]',
            f'        all_goals rw [hn] at hne; cases hne',
            f'      · rw [BatchMachine.advanceAux.eq_def]; split <;> first | rfl | (simp_all)',
            f'      · exact ⟨(FormalSpecAgent.TypedFiringContracts.invariants_clock_irrelevant Approved.model s atMs).symm.trans hadm.valid, hadm.state, hadm.timers, by apply (FormalSpecAgent.TimerRank.wellTimed_iff _).mpr; intro te hte; simp [hnil] at hte⟩',
            f'    | some te =>',
            f'      rw [hn] at hnd',
            f'      rcases nextTimer_optimal s te hn with ⟨hmem, hopt⟩',
            f'      have hge_now : s.now ≤ te.due := (FormalSpecAgent.TimerRank.wellTimed_iff s).mp hadm.timed te hmem',
            f'      by_cases hdue : te.due ≤ atMs',
            f'      · right',
            f'        exact ⟨c, cEm, FSA_ERR_TIMER_STEPS, by simp [evalExtAdvanceAux, hnd, show 0 ≤ te.due by omega, hdue], Or.inl rfl⟩',
            f'      · left',
            f'        have hfut : ∀ e ∈ s.timers, atMs < e.due := fun e he => by have := hopt e he; omega',
            f'        refine ⟨{{ c with nowMs := atMs }}, {{ after := {{ s with now := atMs }}, trace := [] }}, cEm, ?_, ?_, rel_set_now c s atMs hrel hni64, ?_, rfl, hfut, by simpa using hem⟩',
            f'        · rcases {t_aone} c s atMs hrel hadm hni64 hle with ⟨hne, _⟩ | ⟨_, _, _, ha1, _⟩ | ⟨_, _, _, _, _, hne, hd, _⟩ | ⟨_, _, hne, hd, _⟩ | ⟨_, _, _, hne, hd, _⟩' + (' | ⟨_, _, _, hne, hd, _⟩' if has_byte_cap_m else ''),
            f'          · rw [hn] at hne; cases hne',
            f'          · simp [evalExtAdvanceAux, hnd, hdue, ha1, FSA_OK]',
            f'          all_goals (rw [hn] at hne; injection hne with heq; subst heq; omega)',
            f'        · rw [BatchMachine.advanceAux.eq_def]; split <;> first | (simp_all; done) | (rename_i hne; simp only [hn, Option.some.injEq] at hne; subst hne; rw [dite_eq_right hdue])',
            f'        · exact ⟨(FormalSpecAgent.TypedFiringContracts.invariants_clock_irrelevant Approved.model s atMs).symm.trans hadm.valid, hadm.state, hadm.timers, by apply (FormalSpecAgent.TimerRank.wellTimed_iff _).mpr; intro e he; exact Int.le_of_lt (hfut e he)⟩',
            f'  | succ k ih =>',
            f'    rcases {t_aone} c s atMs hrel hadm hni64 hle with ⟨hn, ha1, hr\'⟩ | ⟨te, hn, hgt, ha1, hr\'⟩ | ⟨te, c1, em1, r1, t1, hn, hdue, ha1, hs1, hr1, ha_t1, hem1, hnow1⟩ | ⟨te, r1, hn, hdue, ha1, _⟩ | ⟨te, c1, r1, hn, hdue, ha1⟩' + (' | ⟨te, c1, r1, hn, hdue, ha1⟩' if has_byte_cap_m else ''),
            f'    · left',
            f'      have hnil := nextTimer_none_imp_nil s hn',
            f'      refine ⟨{{ c with nowMs := atMs }}, {{ after := {{ s with now := atMs }}, trace := [] }}, cEm, ?_, ?_, hr\', ?_, rfl, by intro e he; simp [hnil] at he, by simpa using hem⟩',
            f'      · simp [evalExtAdvanceAux, ha1, FSA_OK]',
            f'      · rw [BatchMachine.advanceAux.eq_def]; split <;> first | rfl | (simp_all)',
            f'      · exact ⟨(FormalSpecAgent.TypedFiringContracts.invariants_clock_irrelevant Approved.model s atMs).symm.trans hadm.valid, hadm.state, hadm.timers, by apply (FormalSpecAgent.TimerRank.wellTimed_iff _).mpr; intro e he; simp [hnil] at he⟩',
            f'    · left',
            f'      rcases nextTimer_optimal s te hn with ⟨_, hopt⟩',
            f'      have hfut : ∀ e ∈ s.timers, atMs < e.due := fun e he => by have := hopt e he; omega',
            f'      refine ⟨{{ c with nowMs := atMs }}, {{ after := {{ s with now := atMs }}, trace := [] }}, cEm, ?_, ?_, hr\', ?_, rfl, hfut, by simpa using hem⟩',
            f'      · simp [evalExtAdvanceAux, ha1, FSA_OK]',
            f'      · rw [BatchMachine.advanceAux.eq_def]; split <;> first | (simp_all; done) | (rename_i hne; simp only [hn, Option.some.injEq] at hne; subst hne; rw [dite_eq_right (show ¬ te.due ≤ atMs by omega)])',
            f'      · exact ⟨(FormalSpecAgent.TypedFiringContracts.invariants_clock_irrelevant Approved.model s atMs).symm.trans hadm.valid, hadm.state, hadm.timers, by apply (FormalSpecAgent.TimerRank.wellTimed_iff _).mpr; intro e he; exact Int.le_of_lt (hfut e he)⟩',
            f'    · have hmem := (nextTimer_optimal s te hn).1',
            f'      have hge_now : s.now ≤ te.due := (FormalSpecAgent.TimerRank.wellTimed_iff s).mp hadm.timed te hmem',
            f'      have hprog := FormalSpecAgent.TimerProgress.step_progress Approved.model s atMs te t1 hadm.timed hle hn hdue hs1',
            f'      have hle1 : t1.after.now ≤ atMs := by rw [hnow1]; exact hdue',
            f'      have hnn1 : 0 ≤ t1.after.now := by omega',
            f'      rcases ih c1 t1.after (cEm ++ em1) (iEm ++ t1.emitted) hr1 ha_t1 hnn1 hle1 (emitsMatchIR_append hem hem1) with ⟨c\', b\', cEm\', hax, hbx, hr\', ha\', hn\', hf\', hem\'⟩ | ⟨c\', cEm\', err, hax, herr⟩',
            f'      · left',
            f'        refine ⟨c\', {{ after := b\'.after, trace := t1 :: b\'.trace }}, cEm\', ?_, ?_, hr\', ha\', hn\', hf\', ?_⟩',
            f'        · simp [evalExtAdvanceAux, ha1, hax]',
            f'        · rw [BatchMachine.advanceAux.eq_def]',
            f'          split',
            f'          · rename_i hne; rw [hn] at hne; cases hne',
            f'          · rename_i hne; rw [hn] at hne; cases hne; (try dsimp only)',
            f'            rw [dite_eq_left hdue]; (try dsimp only)',
            f'            split',
            f'            · rename_i f hf; rw [hs1] at hf; cases hf',
            f'            · rename_i tr htr; rw [hs1] at htr; cases htr',
            f'              exact congrArg (fun x : Except _ Batch => match x with | Except.error f => Except.error f | Except.ok rest => Except.ok ({{ after := rest.after, trace := t1 :: rest.trace }} : Batch)) hbx',
            f'        · simpa [List.append_assoc] using hem\'',
            f'      · right; exact ⟨c\', cEm\', err, by simp [evalExtAdvanceAux, ha1, hax], herr⟩',
            f'    · right; exact ⟨{{ c with nowMs := te.due }}, cEm, FSA_ERR_UNCOVERED, by simp [evalExtAdvanceAux, ha1], Or.inr (Or.inl rfl)⟩',
            f'    · right; exact ⟨c1, cEm, FSA_ERR_OVERFLOW, by simp [evalExtAdvanceAux, ha1], ' + ('Or.inr (Or.inr (Or.inl rfl))' if has_byte_cap_m else 'Or.inr (Or.inr rfl)') + '⟩',
            *([f'    · right; exact ⟨c1, cEm, FSA_ERR_BYTE_CAP, by simp [evalExtAdvanceAux, ha1], Or.inr (Or.inr (Or.inr rfl))⟩'] if has_byte_cap_m else []),
            '',
        ])
        _add_thm(t_aaux)

        # 6. advance_refines_{tag}
        t_adv = f'advance_refines_{tag}'
        lines.extend([
            f'theorem {t_adv} (c : CExtMachine) (s : Snapshot) (atMs : Int)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 atMs)',
            f'    (hnonneg : 0 ≤ s.now)',
            f'    (hle : s.now ≤ atMs) :',
            f'    (∃ c\' b emits,',
            f'      evalExtAdvance cfg_{tag} cModule_{tag} c atMs = some (true, c\', emits, FSA_OK) ∧',
            f'      BatchMachine.advance Approved.model s atMs = .ok b ∧',
            f'      ExtTimedStateRelM c\' b.after ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers b.after ∧',
            f'      b.after.now = atMs ∧',
            f'      (∀ te ∈ b.after.timers, atMs < te.due) ∧',
            f'      emitsMatchIR emits (b.trace.flatMap Transition.emitted)) ∨',
            f'    (∃ c\' emits err,',
            f'      evalExtAdvance cfg_{tag} cModule_{tag} c atMs = some (false, c\', emits, err) ∧',
            f'      (err = FSA_ERR_TIMER_STEPS ∨ err = FSA_ERR_UNCOVERED ∨ err = FSA_ERR_OVERFLOW' + (' ∨ err = FSA_ERR_BYTE_CAP' if has_byte_cap_m else '') + ')) := by',
            f'  rcases {t_aaux} cModule_{tag}.maxTimerSteps c s atMs [] [] hrel hadm hni64 hnonneg hle emitsMatchIR_nil with ⟨c\', b, em, hax, hbx, hr\', ha\', hn\', hf\', hem\'⟩ | ⟨c\', em, err, hax, herr⟩',
            f'  · left; refine ⟨c\', b, em, hax, ?_, hr\', ha\', hn\', hf\', by simpa using hem\'⟩',
            f'    unfold BatchMachine.advance; simp only [show ¬ atMs < s.now by omega, ↓reduceDIte]; rw [dite_eq_left hadm.timed]; exact hbx',
            f'  · right; exact ⟨c\', em, err, hax, herr⟩',
            '',
        ])
        _add_thm(t_adv)

        # 7. step_ws_api_reject_{tag}, step_ws_nonmono_{tag}, step_ws_rollback_{tag}
        t_api = f'step_ws_api_reject_{tag}'
        t_nm = f'step_ws_nonmono_{tag}'
        lines.extend([
            f'theorem {t_api} (c : CExtMachine) (nowMs ev : Int) (args : List CExtVal)',
            f'    (hbad : fsaNormExtEventArgs cModule_{tag} ev args ≠ FSA_OK) :',
            f'    evalExtStepWsTimed cfg_{tag} cModule_{tag} c nowMs ev args = some (-(fsaNormExtEventArgs cModule_{tag} ev args), c, [], -1) := by',
            f'  unfold evalExtStepWsTimed',
            f'  have h : (fsaNormExtEventArgs cModule_{tag} ev args != FSA_OK) = true := by simp [bne_iff_ne, hbad]',
            f'  simp [h]',
            '',
            f'theorem {t_nm} (c : CExtMachine) (s : Snapshot) (nowMs ev : Int) (args : List CExtVal)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hwt : FormalSpecAgent.TimerRank.WellTimed s)',
            f'    (hnonneg : 0 ≤ s.now)',
            f'    (hok : fsaNormExtEventArgs cModule_{tag} ev args = FSA_OK)',
            f'    (hlt : nowMs < c.nowMs) :',
            f'    evalExtStepWsTimed cfg_{tag} cModule_{tag} c nowMs ev args = some (-FSA_ERR_NONMONOTONIC, c, [], -1) := by',
            f'  have hlt_s : nowMs < s.now := by rw [← hrel.2.1]; exact hlt',
            f'  have hnd := {t_ndue} c s hrel',
            f'  have hnd_not : ¬(evalExtNextDueMs cModule_{tag} c ≥ 0 ∧ evalExtNextDueMs cModule_{tag} c ≤ nowMs) := by',
            f'    cases hn : nextTimer s with',
            f'    | none => rw [hn] at hnd; simp [hnd]',
            f'    | some te =>',
            f'      rw [hn] at hnd; have hmem := (nextTimer_optimal s te hn).1',
            f'      have hge := (FormalSpecAgent.TimerRank.wellTimed_iff s).mp hwt te hmem; omega',
            f'  have hadv_nm : evalExtAdvance cfg_{tag} cModule_{tag} c nowMs = some (false, c, [], FSA_ERR_NONMONOTONIC) := by',
            f'    unfold evalExtAdvance',
            f'    cases hms : cModule_{tag}.maxTimerSteps with',
            f'    | zero => simp [evalExtAdvanceAux, hnd_not, evalExtAdvanceOne, hlt, FSA_ERR_NONMONOTONIC]',
            f'    | succ k => simp [evalExtAdvanceAux, evalExtAdvanceOne, hlt, FSA_ERR_NONMONOTONIC]',
            f'  unfold evalExtStepWsTimed',
            f'  simp [hok, hadv_nm, FSA_OK, FSA_ERR_NONMONOTONIC, show cfg_{tag}.atomicRollback = {hrb_val} from rfl]',
            '',
        ])
        _add_thm(t_api)
        _add_thm(t_nm)

        if atomic_rb_m:
            t_rb = f'step_ws_rollback_{tag}'
            lines.extend([
                f'theorem {t_rb} (c c\' : CExtMachine) (nowMs ev rc lastRule : Int) (args : List CExtVal) (emits : List CEmit)',
                f'    (hneg : rc < 0)',
                f'    (hrun : evalExtStepWsTimed cfg_{tag} cModule_{tag} c nowMs ev args = some (rc, c\', emits, lastRule)) :',
                f'    c\' = c :=',
                f'  evalExtStepWsTimed_rollback_on_adv_err cfg_{tag} cModule_{tag} c c\' nowMs ev rc lastRule args emits rfl hneg hrun',
                '',
            ])
            _add_thm(t_rb)

        # 8. step_ws_tick_refines_{tag}
        t_wtick = f'step_ws_tick_refines_{tag}'
        lines.extend([
            f'theorem {t_wtick} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 nowMs)',
            f'    (hnonneg : 0 ≤ s.now)',
            f'    (hle : s.now ≤ nowMs) :',
            f'    (∃ c\' b emits,',
            f'      evalExtStepWsTimed cfg_{tag} cModule_{tag} c nowMs (-1) [] = some (FSA_OK, c\', emits, -1) ∧',
            f'      BatchMachine.tick Approved.model s nowMs = .ok b ∧',
            f'      ExtTimedStateRelM c\' b.after ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers b.after ∧',
            f'      b.after.now = nowMs ∧',
            f'      emitsMatchIR emits (b.trace.flatMap Transition.emitted)) ∨',
            f'    (∃ c\' emits err,',
            f'      evalExtStepWsTimed cfg_{tag} cModule_{tag} c nowMs (-1) [] = some (-err, c\', emits, -1) ∧',
            f'      (err = FSA_ERR_TIMER_STEPS ∨ err = FSA_ERR_UNCOVERED ∨ err = FSA_ERR_OVERFLOW' + (' ∨ err = FSA_ERR_BYTE_CAP' if has_byte_cap_m else '') + ')) := by',
            f'  have hnorm : fsaNormExtEventArgs cModule_{tag} (-1) [] = FSA_OK := by decide',
            f'  rcases {t_adv} c s nowMs hrel hadm hni64 hnonneg hle with ⟨c1, b, em, hadv_c, hadv_ir, hr1, ha1, hn1, _, hem1⟩ | ⟨c1, em, err, hadv_c, herr⟩',
            f'  · left',
            f'    have htick_ir : BatchMachine.tick Approved.model s nowMs = .ok b := by',
            f'      unfold BatchMachine.tick; simp [hadv_ir, ha1.valid]',
            f'    refine ⟨c1, b, em, ?_, htick_ir, hr1, ha1, hn1, hem1⟩',
            f'    unfold evalExtStepWsTimed; simp only [hnorm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some, hadv_c, Bool.not_true, show ¬((-1 : Int) ≥ 0) by decide]',
        ])
        if check_invs_m:
            lines.extend([
                f'    have hev_inv := @evalExtInvs_{tag}_of_ir c1 b.after ha1.valid hr1',
                f'    simp only [show cfg_{tag}.checkInvariants = true from rfl, ↓reduceIte]; rw [hev_inv]; simp [FSA_OK]',
            ])
        else:
            lines.append(f'    simp only [show cfg_{tag}.checkInvariants = false from rfl, Bool.false_eq_true, ↓reduceIte, FSA_OK]')
        lines.extend([
            f'  · right',
            f'    refine ⟨{"c" if atomic_rb_m else "c1"}, em, err, ?_, herr⟩',
            f'    have hne : (err != FSA_OK) = true := by rcases herr with ' + ('rfl | rfl | rfl | rfl' if has_byte_cap_m else 'rfl | rfl | rfl') + ' <;> decide',
            f'    have herr_nz : err ≠ 0 := by rcases herr with ' + ('rfl | rfl | rfl | rfl' if has_byte_cap_m else 'rfl | rfl | rfl') + ' <;> decide',
            f'    unfold evalExtStepWsTimed; simp only [hnorm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]; rw [hadv_c]; simp [hne, herr_nz, FSA_OK, show cfg_{tag}.atomicRollback = {hrb_val} from rfl]',
            '',
        ])
        _add_thm(t_wtick)

        # 9. step_ws_refines_{tag}
        t_step = f'step_ws_refines_{tag}'
        lines.extend([
            f'theorem {t_step} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
            f'    (ev : Nat) (args : List CExtVal) (fields : TypedIR.Values)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 nowMs)',
            f'    (hnonneg : 0 ≤ s.now)',
            f'    (hle : s.now ≤ nowMs)',
            f'    (hev : ev ∈ Approved.model.externalEvents)',
            f'    (hargs : argsMatchesIR ev args fields) :',
            f'    (∃ c\' emits ruleIdx b,',
            f'      evalExtStepWsTimed cfg_{tag} cModule_{tag} c nowMs (Int.ofNat ev) args = some (FSA_OK, c\', emits, ruleIdx) ∧',
            f'      BatchMachine.dispatch Approved.model s ev fields nowMs = .ok b ∧',
            f'      ExtTimedStateRelM c\' b.after ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers b.after ∧',
            f'      b.after.now = nowMs ∧',
            f'      emitsMatchIR emits (b.trace.flatMap Transition.emitted)) ∨',
            f'    (∃ c\' emits ruleIdx err,',
            f'      evalExtStepWsTimed cfg_{tag} cModule_{tag} c nowMs (Int.ofNat ev) args = some (-err, c\', emits, ruleIdx) ∧',
            f'      (err = FSA_ERR_TIMER_STEPS ∨ err = FSA_ERR_UNCOVERED ∨ err = FSA_ERR_OVERFLOW' + (' ∨ err = FSA_ERR_BYTE_CAP' if has_byte_cap_m else '') + ')) := by',
            f'  have hnorm : fsaNormExtEventArgs cModule_{tag} (Int.ofNat ev) args = FSA_OK := fsaNorm_ext_ok_{tag} ev args fields hev hargs',
        ])
        lines.extend([
            f'  rcases {t_adv} c s nowMs hrel hadm hni64 hnonneg hle with ⟨c1, b1, em1, hadv_c, hadv_ir, hr1, ha1, hn1, hfut1, hem1⟩ | ⟨c1, em1, err, hadv_c, herr⟩',
            f'  · have hwt1 : FormalSpecAgent.TimerRank.WellTimed {{ b1.after with now := nowMs }} := by',
            f'      apply (FormalSpecAgent.TimerRank.wellTimed_iff _).mpr; intro te hte; exact Int.le_of_lt (hfut1 te hte)',
            f'    have hr1_eq : {{ c1 with nowMs := nowMs }} = c1 := by cases c1; dsimp only; congr; exact (hr1.2.1.trans hn1).symm',
            f'    have hs1_eq : {{ b1.after with now := nowMs }} = b1.after := by cases hb : b1.after with | mk v st n tm => simp only [hb] at hn1 ⊢; exact congrArg (fun x => Snapshot.mk v st x tm) hn1.symm',
            f'    rcases {t_fext} c1 b1.after nowMs ev args fields hr1 ha1 hni64 hwt1 hev hargs with ⟨c2, em2, r2, t2, hf_c, hf_ir, hr2, ha2, hem2, hnow2⟩ | ⟨r2, hf_c, hf_ir⟩ | ⟨c2, r2, hf_c⟩' + (' | ⟨c2, r2, hf_c⟩' if has_byte_cap_m else ''),
            f'    · left',
            f'      have hdisp_ir : BatchMachine.dispatch Approved.model s ev fields nowMs = .ok {{ after := t2.after, trace := b1.trace ++ [t2] }} := by',
            f'        have hf_ir\' : fire Approved.model b1.after ev fields none = .ok t2 := by dsimp only at hs1_eq; rwa [hs1_eq] at hf_ir',
            f'        unfold BatchMachine.dispatch; simp only [hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadv_ir, external, hn1, show ¬ nowMs < nowMs by omega, hs1_eq]',
            f'        cases hn : nextTimer b1.after with',
            f'        | none => simp [hf_ir\']',
            f'        | some te => have := hfut1 te (nextTimer_optimal b1.after te hn).1; simp [show ¬ te.due ≤ nowMs by omega, hf_ir\']',
            f'      refine ⟨c2, em1 ++ em2, r2, {{ after := t2.after, trace := b1.trace ++ [t2] }}, ?_, hdisp_ir, hr2, ha2, hnow2, by simpa [List.flatMap_append] using emitsMatchIR_append hem1 hem2⟩',
            f'      unfold evalExtStepWsTimed; rw [hr1_eq] at hf_c',
            f'      have hev_nn : Int.ofNat ev ≥ 0 := by change (ev : Int) ≥ 0; omega',
            f'      simp only [hnorm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]; rw [hadv_c]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev_nn, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK]',
            f'    · right',
            f'      refine ⟨{"c" if atomic_rb_m else "c1"}, em1, r2, FSA_ERR_UNCOVERED, ?_, Or.inr (Or.inl rfl)⟩',
            f'      unfold evalExtStepWsTimed; rw [hr1_eq] at hf_c',
            f'      have hev_nn : Int.ofNat ev ≥ 0 := by change (ev : Int) ≥ 0; omega',
            f'      simp only [hnorm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]; rw [hadv_c]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev_nn, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, FSA_ERR_UNCOVERED, show cfg_{tag}.atomicRollback = {hrb_val} from rfl]',
            f'    · right',
            f'      refine ⟨{"c" if atomic_rb_m else "c2"}, em1, r2, FSA_ERR_OVERFLOW, ?_, ' + ('Or.inr (Or.inr (Or.inl rfl))' if has_byte_cap_m else 'Or.inr (Or.inr rfl)') + '⟩',
            f'      unfold evalExtStepWsTimed; rw [hr1_eq] at hf_c',
            f'      have hev_nn : Int.ofNat ev ≥ 0 := by change (ev : Int) ≥ 0; omega',
            f'      simp only [hnorm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]; rw [hadv_c]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev_nn, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, FSA_ERR_OVERFLOW, show cfg_{tag}.atomicRollback = {hrb_val} from rfl]',
            *([f'    · right',
               f'      refine ⟨{"c" if atomic_rb_m else "c2"}, em1, r2, FSA_ERR_BYTE_CAP, ?_, Or.inr (Or.inr (Or.inr rfl))⟩',
               f'      unfold evalExtStepWsTimed; rw [hr1_eq] at hf_c',
               f'      have hev_nn : Int.ofNat ev ≥ 0 := by change (ev : Int) ≥ 0; omega',
               f'      simp only [hnorm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]; rw [hadv_c]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev_nn, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, FSA_ERR_BYTE_CAP, show cfg_{tag}.atomicRollback = {hrb_val} from rfl]'] if has_byte_cap_m else []),
            f'  · right',
            f'    refine ⟨{"c" if atomic_rb_m else "c1"}, em1, -1, err, ?_, herr⟩',
            f'    have hne : (err != FSA_OK) = true := by rcases herr with ' + ('rfl | rfl | rfl | rfl' if has_byte_cap_m else 'rfl | rfl | rfl') + ' <;> decide',
            f'    have herr_nz : err ≠ 0 := by rcases herr with ' + ('rfl | rfl | rfl | rfl' if has_byte_cap_m else 'rfl | rfl | rfl') + ' <;> decide',
            f'    unfold evalExtStepWsTimed; simp only [hnorm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]; rw [hadv_c]; simp [hne, herr_nz, FSA_OK, show cfg_{tag}.atomicRollback = {hrb_val} from rfl]',
            '',
        ])
        _add_thm(t_step)

        # 10. multi_step_trace_refines_{tag}
        t_trace = f'multi_step_trace_refines_{tag}'
        lines.extend([
            f'def runExtTimedTrace_{tag} (c : CExtMachine) (emAcc : List CEmit) :',
            f'    List (Int × Nat × List CExtVal × TypedIR.Values) →',
            f'    Option (Bool × CExtMachine × List CEmit × Int)',
            f'  | [] => some (true, c, emAcc, FSA_OK)',
            f'  | (nowMs, ev, args, _) :: rest => do',
            f'      let (rc, c\', ems, _) ← evalExtStepWsTimed cfg_{tag} cModule_{tag} c nowMs (Int.ofNat ev) args',
            f'      if rc == FSA_OK then',
            f'        runExtTimedTrace_{tag} c\' (emAcc ++ ems) rest',
            f'      else',
            f'        some (false, c\', emAcc ++ ems, rc)',
            '',
            *(
                [
                    f'def runIRTimedTrace (s : Snapshot) (emAcc : List TypedMachine.Message) :',
                    f'    List (Int × Nat × List CExtVal × TypedIR.Values) →',
                    f'    Option (Snapshot × List TypedMachine.Message)',
                    f'  | [] => some (s, emAcc)',
                    f'  | (nowMs, ev, _, fields) :: rest =>',
                    f'      match BatchMachine.dispatch Approved.model s ev fields nowMs with',
                    f'      | .ok b => runIRTimedTrace b.after (emAcc ++ b.trace.flatMap Transition.emitted) rest',
                    f'      | .error _ => none',
                    f'',
                    f'def validTimedTraceFrom (now0 : Int) : List (Int × Nat × List CExtVal × TypedIR.Values) → Prop',
                    f'  | [] => True',
                    f'  | (nowMs, ev, args, fields) :: rest =>',
                    f'      inI64 nowMs ∧ now0 ≤ nowMs ∧ ev ∈ Approved.model.externalEvents ∧ argsMatchesIR ev args fields ∧ validTimedTraceFrom nowMs rest',
                    f'',
                ] if mode == ref_mode else []
            ),
            f'theorem {t_trace} (steps : List (Int × Nat × List CExtVal × TypedIR.Values))',
            f'    (c : CExtMachine) (s : Snapshot) (cEm : List CEmit) (iEm : List TypedMachine.Message)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hnonneg : 0 ≤ s.now)',
            f'    (hem : emitsMatchIR cEm iEm)',
            f'    (hv : validTimedTraceFrom s.now steps) :',
            f'    (∃ c\' s\' cEm\' iEm\',',
            f'      runExtTimedTrace_{tag} c cEm steps = some (true, c\', cEm\', FSA_OK) ∧',
            f'      runIRTimedTrace s iEm steps = some (s\', iEm\') ∧',
            f'      ExtTimedStateRelM c\' s\' ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers s\' ∧',
            f'      emitsMatchIR cEm\' iEm\') ∨',
            f'    (∃ c\' cEm\' err,',
            f'      runExtTimedTrace_{tag} c cEm steps = some (false, c\', cEm\', -err) ∧',
            f'      (err = FSA_ERR_TIMER_STEPS ∨ err = FSA_ERR_UNCOVERED ∨ err = FSA_ERR_OVERFLOW' + (' ∨ err = FSA_ERR_BYTE_CAP' if has_byte_cap_m else '') + ')) := by',
            f'  induction steps generalizing c s cEm iEm with',
            f'  | nil => left; exact ⟨c, s, cEm, iEm, rfl, rfl, hrel, hadm, hem⟩',
            f'  | cons hd rest ih =>',
            f'    rcases hd with ⟨nowMs, ev, args, fields⟩',
            f'    rcases hv with ⟨hni64, hle, hev, hargs, hv_rest⟩',
            f'    rcases {t_step} c s nowMs ev args fields hrel hadm hni64 hnonneg hle hev hargs with ⟨c1, em1, r1, b1, hs1, hd1, hr1, ha1, hnow1, hem1⟩ | ⟨c1, em1, r1, err, hs1, herr⟩',
            f'    · have hrc : runExtTimedTrace_{tag} c cEm ((nowMs, ev, args, fields) :: rest) = runExtTimedTrace_{tag} c1 (cEm ++ em1) rest := by',
            f'        simp only [runExtTimedTrace_{tag}, hs1, FSA_OK, beq_self_eq_true, ↓reduceIte, bind, Option.bind_some]',
            f'      have hri : runIRTimedTrace s iEm ((nowMs, ev, args, fields) :: rest) = runIRTimedTrace b1.after (iEm ++ b1.trace.flatMap Transition.emitted) rest := by',
            f'        simp only [runIRTimedTrace, hd1]',
            f'      rw [hrc, hri]',
            f'      exact ih c1 b1.after (cEm ++ em1) (iEm ++ b1.trace.flatMap Transition.emitted) hr1 ha1 (by omega) (emitsMatchIR_append hem hem1) (hnow1 ▸ hv_rest)',
            f'    · right; refine ⟨c1, cEm ++ em1, err, ?_, herr⟩',
            f'      have hne : ((-err) == FSA_OK) = false := by rcases herr with ' + ('rfl | rfl | rfl | rfl' if has_byte_cap_m else 'rfl | rfl | rfl') + ' <;> decide',
            f'      simp only [runExtTimedTrace_{tag}, hs1, hne, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]',
            '',
        ])
        _add_thm(t_trace)

    # 11. Cross-mode `strict_fast_obs_equiv`
    if modes == ['system-fast', 'system-strict']:
        t_equiv = 'strict_fast_obs_equiv'
        lines.extend([
            f'theorem {t_equiv} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
            f'    (ev : Nat) (args : List CExtVal) (fields : TypedIR.Values)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 nowMs)',
            f'    (hnonneg : 0 ≤ s.now)',
            f'    (hle : s.now ≤ nowMs)',
            f'    (hev : ev ∈ Approved.model.externalEvents)',
            f'    (hargs : argsMatchesIR ev args fields)',
            f'    (cF : CExtMachine) (emitsF : List CEmit) (rF : Int)',
            f'    (cS : CExtMachine) (emitsS : List CEmit) (rS : Int)',
            f'    (hsF : evalExtStepWsTimed cfg_fast cModule_fast c nowMs (Int.ofNat ev) args = some (FSA_OK, cF, emitsF, rF))',
            f'    (hsS : evalExtStepWsTimed cfg_strict cModule_strict c nowMs (Int.ofNat ev) args = some (FSA_OK, cS, emitsS, rS)) :',
            f'    ∃ b, BatchMachine.dispatch Approved.model s ev fields nowMs = .ok b ∧',
            f'         ExtTimedStateRelM cF b.after ∧ ExtTimedStateRelM cS b.after ∧',
            f'         cF.state = cS.state ∧ cF.nowMs = cS.nowMs ∧ emitsF = emitsS ∧',
            f'         (∀ i, i < {num_timers} → cF.active i = cS.active i ∧ (cF.active i = true → cF.due i = cS.due i)) := by',
            f'  rcases step_ws_refines_fast c s nowMs ev args fields hrel hadm hni64 hnonneg hle hev hargs with ⟨cF\', emF\', rF\', bF, h1F, hdF, hrF, _, _, hemF⟩ | ⟨_, _, _, errF, h1F, herrF⟩',
            f'  · rcases step_ws_refines_strict c s nowMs ev args fields hrel hadm hni64 hnonneg hle hev hargs with ⟨cS\', emS\', rS\', bS, h1S, hdS, hrS, _, _, hemS⟩ | ⟨_, _, _, errS, h1S, herrS⟩',
            f'    · rw [hsF] at h1F; simp only [Option.some.injEq, Prod.mk.injEq] at h1F; rcases h1F with ⟨_, hcF, hemF_eq, _⟩',
            f'      rw [hsS] at h1S; simp only [Option.some.injEq, Prod.mk.injEq] at h1S; rcases h1S with ⟨_, hcS, hemS_eq, _⟩',
            f'      subst hcF; subst hemF_eq; subst hcS; subst hemS_eq',
            f'      rw [hdF] at hdS; injection hdS with hb; subst hb',
            f'      refine ⟨bF, hdF, hrF, hrS, hrF.1.trans hrS.1.symm, hrF.2.1.trans hrS.2.1.symm, emitsMatchIR_eq hemF hemS, fun i hi => ?_⟩',
            f'      constructor',
            f'      · cases hAF : cF.active i <;> cases hAS : cS.active i',
            f'        · rfl',
            f'        · rcases hrS.2.2.2.2.2.2.2 i hi hAS with ⟨te, hm, hteq, _⟩',
            f'          have := (hrF.2.2.2.2.2.2.1 te hm).2.1; rw [hteq, (timer_bij1 i hi).2, hAF] at this; cases this',
            f'        · rcases hrF.2.2.2.2.2.2.2 i hi hAF with ⟨te, hm, hteq, _⟩',
            f'          have := (hrS.2.2.2.2.2.2.1 te hm).2.1; rw [hteq, (timer_bij1 i hi).2, hAS] at this; cases this',
            f'        · rfl',
            f'      · intro hAF',
            f'        rcases hrF.2.2.2.2.2.2.2 i hi hAF with ⟨te, hm, hteq, hdueF, _⟩',
            f'        have hdueS := (hrS.2.2.2.2.2.2.1 te hm).2.2.1',
            f'        rw [hteq, (timer_bij1 i hi).2] at hdueS; rw [← hdueF, hdueS]',
            f'    · rw [hsS] at h1S; simp only [Option.some.injEq, Prod.mk.injEq] at h1S',
            f'      rcases herrS with ' + ('rfl | rfl | rfl | rfl' if has_byte_cap_m else 'rfl | rfl | rfl') + ' <;> simp [FSA_OK, FSA_ERR_TIMER_STEPS, FSA_ERR_UNCOVERED, FSA_ERR_OVERFLOW' + (', FSA_ERR_BYTE_CAP' if has_byte_cap_m else '') + '] at h1S',
            f'  · rw [hsF] at h1F; simp only [Option.some.injEq, Prod.mk.injEq] at h1F',
            f'    rcases herrF with ' + ('rfl | rfl | rfl | rfl' if has_byte_cap_m else 'rfl | rfl | rfl') + ' <;> simp [FSA_OK, FSA_ERR_TIMER_STEPS, FSA_ERR_UNCOVERED, FSA_ERR_OVERFLOW' + (', FSA_ERR_BYTE_CAP' if has_byte_cap_m else '') + '] at h1F',
            '',
        ])
        _add_thm(t_equiv)

    lines.append('end TVProof\n')
    return '\n'.join(lines), theorems


def _shard_timed_proof(proof_src: str, chunk_size: int = 8) -> tuple[str, list[tuple[str, str]], str]:
    """Split a generated `TVProof.lean` deterministically into:
    - `TVShared.lean` (preamble, state relation, invariants, guards, certs)
    - `TVShard_{k}.lean` chunks (each holding up to `chunk_size` rule theorems)
    - `TVProof.lean` tail (fire/advance/step_ws/trace/obs_equiv theorems).
    """
    lines = proof_src.splitlines()
    ns_idx = next(i for i, l in enumerate(lines) if l == 'namespace TVProof')
    open_end = ns_idx + 1
    while open_end < len(lines) and (lines[open_end].startswith('open ') or lines[open_end].startswith('set_option ') or lines[open_end] == ''):
        open_end += 1
    top_imports = [l for l in lines[:ns_idx] if l.strip()]
    shard_header_lines = [l for l in lines[ns_idx:open_end] if l.strip()]

    decl_re = re.compile(r'^(?:@\[[^\]]+\]\s+)?(?:private\s+)?(?:theorem|def|abbrev|inductive|structure)\s+([A-Za-z0-9_]+)\b')
    rule_re = re.compile(r'^(?:rule_\d+_refines_|ls_(?:fast|strict)_r\d+_chk_)')
    tail_prefixes = (
        'fire_refines_',
        'advance_one_refines_',
        'tick_one_ws_refines_',
        'advanceAux_refines_',
        'advance_refines_',
        'step_ws_',
        'runExtTimedTrace_',
        'runIRTimedTrace',
        'validTimedTraceFrom',
        'multi_step_trace_refines_',
        'strict_fast_obs_equiv',
    )

    body_lines = lines[open_end:]
    end_idx = len(body_lines)
    for i in range(len(body_lines) - 1, -1, -1):
        if body_lines[i] == 'end TVProof':
            end_idx = i
            break
    body_lines = body_lines[:end_idx]

    decls: list[tuple[str, list[str]]] = []
    cur_name: str | None = None
    cur_lines: list[str] = []
    for l in body_lines:
        m = decl_re.match(l)
        if m:
            if cur_name is not None:
                decls.append((cur_name, cur_lines))
            cur_name = m.group(1)
            cur_lines = [l]
        else:
            if cur_name is None:
                if l.strip():
                    cur_name = '__header__'
                    cur_lines = [l]
            else:
                cur_lines.append(l)
    if cur_name is not None:
        decls.append((cur_name, cur_lines))

    def _promote(dlines: list[str]) -> list[str]:
        if not dlines:
            return dlines
        first = re.sub(r'^((?:@\[[^\]]+\]\s+)?)private\s+(theorem|def|abbrev)\s+', r'\1\2 ', dlines[0])
        return [first, *dlines[1:]]

    shared_chunks: list[str] = []
    rule_chunks: list[str] = []
    tail_chunks: list[str] = []
    pending_ls: dict[tuple[str, str], list[str]] = {}
    ls_re = re.compile(r'^ls_(fast|strict)_r(\d+)_chk_\d+$')
    rule_id_re = re.compile(r'^rule_(\d+)_refines_(fast|strict)$')
    for dname, dlines in decls:
        text = '\n'.join(_promote(dlines)).rstrip()
        lm = ls_re.match(dname)
        rm = rule_id_re.match(dname)
        if lm:
            pending_ls.setdefault((lm.group(1), lm.group(2)), []).append(text)
        elif rm:
            key = (rm.group(2), rm.group(1))
            helpers = pending_ls.pop(key, [])
            rule_chunks.append('\n\n'.join([*helpers, text]))
        elif rule_re.match(dname):
            rule_chunks.append(text)
        elif dname.startswith(tail_prefixes):
            tail_chunks.append(text)
        else:
            shared_chunks.append(text)
    for leftover in pending_ls.values():
        rule_chunks.extend(leftover)

    set_opts = [l for l in top_imports if l.startswith('set_option ')]
    base_imps = [l for l in top_imports if l.startswith('import ')]
    shared_src = '\n'.join([
        *base_imps,
        *set_opts,
        '',
        *shard_header_lines,
        '',
        '\n\n'.join(shared_chunks),
        '',
        'end TVProof',
        '',
    ])

    shards: list[tuple[str, str]] = []
    cur_group: list[str] = []
    cur_lines_cnt = 0
    _max_rules_per_shard = min(chunk_size, 6)
    _max_lines_per_shard = 1500
    _max_bytes_per_shard = 800000
    cur_bytes_cnt = 0
    for rtxt in rule_chunks:
        r_lc = rtxt.count('\n') + 1
        r_bc = len(rtxt)
        if cur_group and (len(cur_group) >= _max_rules_per_shard or cur_lines_cnt + r_lc > _max_lines_per_shard or cur_bytes_cnt + r_bc > _max_bytes_per_shard):
            sname = f'TVShard_{len(shards)}'
            ssrc = '\n'.join([
                'import TVShared',
                *set_opts,
                '',
                *shard_header_lines,
                '',
                '\n\n'.join(cur_group),
                '',
                'end TVProof',
                '',
            ])
            shards.append((sname, ssrc))
            cur_group = []
            cur_lines_cnt = 0
            cur_bytes_cnt = 0
        cur_group.append(rtxt)
        cur_lines_cnt += r_lc
        cur_bytes_cnt += r_bc
    if cur_group:
        sname = f'TVShard_{len(shards)}'
        ssrc = '\n'.join([
            'import TVShared',
            *set_opts,
            '',
            *shard_header_lines,
            '',
            '\n\n'.join(cur_group),
            '',
            'end TVProof',
            '',
        ])
        shards.append((sname, ssrc))

    proof_imports = ['import TVShared', *(f'import {sn}' for sn, _ in shards)]
    tail_src = '\n'.join([
        *proof_imports,
        *set_opts,
        '',
        *shard_header_lines,
        '',
        '\n\n'.join(tail_chunks),
        '',
        'end TVProof',
        '',
    ])
    return shared_src, shards, tail_src


def run_ext_timed_tv_check(
    *,
    model_path: Path,
    model: dict[str, Any],
    c_source: Path,
    include_dirs: list[Path],
    config_mode: str,
    lean_bin: str,
    out_dir: Path,
    clang_bin: str = 'clang',
    bounds_cert_path: Path | None = None,
    formal_framework_path: Path | None = None,
    module_id: str | None = None,
    extra_defines: list[str] | None = None,
    base_oleans_dir: Path | None = None,
) -> dict[str, Any]:
    """Run full M3c timed extended EFSM translation validation against real `.c`/`.h` files."""
    from .tv_check import (
        TVCheckError,
        TV_MODULES,
        _audit_no_sorry,
        _git_head_best_effort,
        _parse_axioms,
        _sha256_file,
        _verify_bounds_cert,
    )

    modes = ['system-fast', 'system-strict'] if config_mode == 'both' else [config_mode]
    parsed_by_mode: dict[str, dict[str, Any]] = {}
    for mode in modes:
        defs = ['FSA_SYSTEM_MODULE=1', *(extra_defines or [])]
        if mode == 'system-strict':
            defs.append('FSA_STRICT=1')
        parsed_by_mode[mode] = parse_c_module(
            c_source,
            include_dirs=include_dirs,
            defines=defs,
            clang=clang_bin,
        )
        if not (parsed_by_mode[mode]['is_ext_timed_subset'] or parsed_by_mode[mode]['is_ext_bytes_subset']):
            raise TVCheckError(f'{c_source.name} is outside ext_timed TV subset')

    ref_mode = modes[0]
    rt_header = next(
        (Path(hp) for hp in parsed_by_mode[ref_mode]['headers'] if Path(hp).name == 'fsa_lib_runtime.h'),
        None,
    )
    if rt_header is None:
        raise TVCheckError('Could not locate included fsa_lib_runtime.h in dependency scan')
    rt_defs = parse_runtime_subset_defs(rt_header, include_dirs=include_dirs, clang=clang_bin)

    # Verify bounds-cert whenever cert sites exist or cert was supplied
    cert_meta = None
    cert_site_records: list[dict[str, Any]] = []
    has_certs = bool(parsed_by_mode[ref_mode]['raw_cert_calls'])
    if has_certs and bounds_cert_path is None:
        raise TVCheckError(
            f'{c_source.name} contains {len(parsed_by_mode[ref_mode]["raw_cert_calls"])} fsa_rt_*_cert calls but no --bounds-cert supplied'
        )
    if bounds_cert_path is not None:
        cert_meta, cert_site_records = _verify_bounds_cert(
            Path(bounds_cert_path).resolve(),
            model_path,
            model,
            parsed_by_mode[ref_mode],
            Path(formal_framework_path).resolve() if formal_framework_path else None,
            scalar_only=True,
        )

    out_dir.mkdir(parents=True)
    lean_dir = Path(__file__).resolve().parent / 'lean'
    base_oleans_p = Path(base_oleans_dir).resolve() if base_oleans_dir is not None else None
    if base_oleans_p is None:
        for mod in (*BASE_LEAN_MODULES, *TV_MODULES):
            shutil.copy2(lean_dir / f'{mod}.lean', out_dir / f'{mod}.lean')
        modules_to_build = (*BASE_LEAN_MODULES, *TV_MODULES, 'Approved', 'CArtifact', 'TVProof')
        lean_path_val = str(out_dir)
    else:
        for mod in (*BASE_LEAN_MODULES, *TV_MODULES):
            if not (base_oleans_p / f'{mod}.olean').is_file():
                raise TVCheckError(f'Missing precompiled {mod}.olean in --base-oleans {base_oleans_p}')
        modules_to_build = ('Approved', 'CArtifact', 'TVProof')
        lean_path_val = f'{out_dir}:{base_oleans_p}'

    approved_src, _ = lean_timed_contracts.render(model)
    (out_dir / 'Approved.lean').write_text(approved_src, encoding='utf-8')

    c_parts = ['import TVExtCore', '', 'namespace CArtifact', 'open FormalSpecAgent', 'open FormalSpecAgent.TVExtCore', '']
    for mode in modes:
        tag = 'fast' if mode == 'system-fast' else 'strict'
        c_parts.append(_render_timed_c_module_def(tag, parsed_by_mode[mode], model=model))
    c_parts.append('end CArtifact\n')
    (out_dir / 'CArtifact.lean').write_text('\n'.join(c_parts), encoding='utf-8')

    proof_src, theorem_names = _render_timed_lean_proof_file(
        model=model,
        approved_src=approved_src,
        modes=modes,
        parsed_by_mode=parsed_by_mode,
        cert_site_records=cert_site_records,
    )
    use_sharding = len(model.get('transitions', [])) > 12
    env = dict(__import__('os').environ, LEAN_PATH=lean_path_val)

    def _compile_lean_mod(mod: str, timeout_s: int = 300) -> None:
        proc = subprocess.run(
            [lean_bin, '-o', f'{mod}.olean', f'{mod}.lean'],
            cwd=out_dir, env=env, capture_output=True, text=True, timeout=timeout_s, check=False,
        )
        if proc.returncode != 0:
            raise TVCheckError(f'Lean check failed in {mod}.lean (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}')

    if use_sharding:
        shared_src, shards, tail_src = _shard_timed_proof(proof_src, chunk_size=8)
        _audit_no_sorry(shared_src, 'TVShared.lean')
        (out_dir / 'TVShared.lean').write_text(shared_src, encoding='utf-8')
        for sname, ssrc in shards:
            _audit_no_sorry(ssrc, f'{sname}.lean')
            (out_dir / f'{sname}.lean').write_text(ssrc, encoding='utf-8')
        _audit_no_sorry(tail_src, 'TVProof.lean')
        (out_dir / 'TVProof.lean').write_text(tail_src, encoding='utf-8')

        audit_src = 'import TVProof\n' + ''.join(f'#print axioms TVProof.{t}\n' for t in theorem_names)
        (out_dir / 'TVAudit.lean').write_text(audit_src, encoding='utf-8')

        pre_mods = (*(m for m in modules_to_build if m != 'TVProof'), 'TVShared')
        for mod in pre_mods:
            _compile_lean_mod(mod, timeout_s=300)
        if shards:
            with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, __import__('os').cpu_count() or 4)) as pool:
                futs = [pool.submit(_compile_lean_mod, sname, 300) for sname, _ in shards]
                for fut in futs:
                    fut.result()
        _compile_lean_mod('TVProof', timeout_s=300)
    else:
        _audit_no_sorry(proof_src, 'TVProof.lean')
        (out_dir / 'TVProof.lean').write_text(proof_src, encoding='utf-8')

        audit_src = 'import TVProof\n' + ''.join(f'#print axioms TVProof.{t}\n' for t in theorem_names)
        (out_dir / 'TVAudit.lean').write_text(audit_src, encoding='utf-8')

        for mod in modules_to_build:
            _compile_lean_mod(mod, timeout_s=300)

    aud_proc = subprocess.run(
        [lean_bin, 'TVAudit.lean'],
        cwd=out_dir, env=env, capture_output=True, text=True, timeout=60, check=False,
    )
    if aud_proc.returncode != 0:
        raise TVCheckError(f'Lean axiom audit failed:\n{aud_proc.stdout}\n{aud_proc.stderr}')
    axioms_map = _parse_axioms(aud_proc.stdout + '\n' + aud_proc.stderr, theorem_names)

    report_guards_ov = sorted({
        gi
        for gi, g_ast in parsed_by_mode[ref_mode]['parsed_bodies']['eval_guard']['guards'].items()
        if _guard_may_overflow(g_ast, parsed_by_mode[ref_mode]['parsed_bodies']['expr_helpers'])
    })
    report_bc_rules = sorted({
        ri
        for ri, aidx in enumerate(parsed_by_mode[ref_mode]['tables']['rule_aidx'])
        if any(
            s['kind'] in ('if_append_bvar', 'append_bvar')
            for s in parsed_by_mode[ref_mode]['parsed_bodies']['run_action']['actions'][aidx]
        )
    })
    report = {
        'schema': 'fsa-tv-check-v1',
        'status': 'lean_proved',
        'subset': 'ext_timed',
        'module': module_id or model_path.stem,
        'model_path': str(model_path),
        'model_sha256': _sha256_file(model_path),
        'c_source': str(c_source),
        'c_sha256': _sha256_file(c_source),
        'fsa_commit': _git_head_best_effort(Path(__file__).resolve().parents[1]),
        'modes': modes,
        'rules_total': len(model.get('transitions', [])),
        'rules_proved': len(model.get('transitions', [])),
        'timers_total': (parsed_by_mode[ref_mode]['parsed_bodies'].get('timer_info') or {}).get('num_timers', 0),
        'timer_info': parsed_by_mode[ref_mode]['parsed_bodies']['timer_info'],
        'commit_before_emit_verified': bool(parsed_by_mode[ref_mode]['parsed_bodies']['run_action']['commit_before_emit']),
        'guard_overflow_possible': report_guards_ov,
        'runtime_byte_cap_possible': bool(report_bc_rules),
        'runtime_byte_cap_rules': report_bc_rules,
        'bounds_cert': cert_meta,
        'cert_sites': cert_site_records,
        'theorems_proved': theorem_names,
        'axioms': axioms_map,
        'runtime_contracts': TIMED_RUNTIME_CONTRACTS,
        'runtime_header_sha256': rt_defs.get('header_sha256'),
        'tcb_and_assumptions': TCB_AND_ASSUMPTIONS,
        'evidence_buckets': {
            'lean_proved': len(theorem_names),
            'lean_proved_cert_sites': len(cert_site_records),
            'external_tool_proved': 0,
            'bounded': 0,
            'contract_dependent': len(TIMED_RUNTIME_CONTRACTS),
            'unsupported': 0,
            'failed': 0,
            'not_run': 0,
        },
    }
    (out_dir / 'tv-report.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    md = [
        f'# Translation Validation Report: `{report["module"]}` (`ext_timed`)',
        '',
        '- Status: **`lean_proved`**',
        f'- Modes: `{", ".join(modes)}`',
        f'- Rules proved: **{report["rules_proved"]}/{report["rules_total"]}**',
        f'- Timers verified: **{report["timers_total"]}**',
        f'- Cert sites proved: **{len(cert_site_records)}**',
        f'- Commit-before-emit verified: `{report["commit_before_emit_verified"]}`',
        f'- Guard overflow fail-stop possible (`FSA_ERR_OVERFLOW`): `{report_guards_ov}`',
        f'- Runtime byte-cap fail-stop possible (`FSA_ERR_BYTE_CAP`): `{bool(report_bc_rules)}` (rules `{report_bc_rules}`)',
        f'- Theorems proved: **{len(theorem_names)}** (zero `sorry`, standard axioms only)',
        f'- Runtime contracts (`contract_dependent`): **{len(TIMED_RUNTIME_CONTRACTS)}**',
    ]
    (out_dir / 'tv-summary.md').write_text('\n'.join(md) + '\n', encoding='utf-8')
    return report
