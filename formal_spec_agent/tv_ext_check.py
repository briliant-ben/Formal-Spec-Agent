"""Generic M3b Translation Validation checker for timer-free extended EFSMs
(bytes variables, typed event fields, emit buffers, commit-before-emit,
guard memoization, shared pure helpers, pack/slice/concat/checksum).

Invoked by `tv_check.py` for modules where `is_ext_bytes_subset` is true.
Zero protocol-specific names or rule answers are hardcoded here.
"""
from __future__ import annotations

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


EXT_RUNTIME_CONTRACTS = [
    {'symbol': 'fsa_rt_slice', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaSliceSub', 'note': 'Zero-copy slice bounds & byte_cap check; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_cat', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaConcatv', 'note': 'Arena-backed concat with headroom prepend in fast mode; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_cat3', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaConcatv', 'note': '3-part arena concat; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_cat4', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaConcatv', 'note': '4-part arena concat; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_catv', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaConcatv', 'note': 'N-part arena concat; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_csum', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaChecksum16v', 'note': 'RFC 1071 16-bit one\'s complement checksum; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_csumv', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaChecksum16v', 'note': 'Vectored RFC 1071 checksum; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_len_cap', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaLenCap', 'note': 'Length cap guard returning FSA_ERR_BYTE_CAP; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_assign', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaAssignBvar', 'note': 'Bounded memmove into byte-var slot; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_rt_pe_bytes', 'status': 'contract_dependent', 'lean_model': 'TVExtCore.evalExtFields', 'note': 'Pending emit byte-slice retention/copy; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_pk8', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaPack8', 'note': 'Big-endian 1-byte pack; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_pk16', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaPack16', 'note': 'Big-endian 2-byte pack; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_pk32', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaPack32', 'note': 'Big-endian 4-byte pack; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_slice_eq', 'status': 'contract_dependent', 'lean_model': 'TVRuntime.fsaSliceEq', 'note': 'Length + memcmp slice equality; C body not yet CBMC/Frama-C proved.'},
    {'symbol': 'fsa_norm_event_args', 'status': 'contract_dependent', 'lean_model': 'TVExtCore.fsaNormExtEventArgs', 'note': 'Event origin/arity/kind/byte_cap normalization; C body not yet CBMC/Frama-C proved.'},
]


def _lint(n: int) -> str:
    return f'({n} : Int)' if n < 0 else str(n)


def _lbytes(bs: list[int]) -> str:
    if not bs:
        return '([] : Bytes)'
    inner = ', '.join(f'⟨{b}, by decide⟩' for b in bs)
    return f'([{inner}] : Bytes)'


def _llist_nat(xs: list[int]) -> str:
    return '[' + ', '.join(str(x) for x in xs) + ']'


def _llist_int(xs: list[int]) -> str:
    return '[' + ', '.join(_lint(x) for x in xs) + ']'


def _lmat_nat(mat: list[list[int]]) -> str:
    return '[' + ', '.join(_llist_nat(r) for r in mat) + ']'


def _lmat_int(mat: list[list[int]]) -> str:
    return '[' + ', '.join(_llist_int(r) for r in mat) + ']'


class _ExtLowerer:
    """Lower parsed extended C AST (`tv_c_frontend`) into `TVExtCore.CExt{I,B}Expr` / `CExtStmt`."""

    def __init__(self, parsed: dict[str, Any]) -> None:
        self.parsed = parsed
        self.pb = parsed['parsed_bodies']
        self.byte_lits: dict[str, list[int]] = self.pb['byte_literals']
        self.helpers: dict[str, Any] = self.pb['expr_helpers']
        self.push_msgs: dict[str, Any] = self.pb['push_msgs']
        self.etmpls: dict[str, Any] = self.pb['etmpls']
        self.next_loc_int = 0
        self.next_loc_bytes = 0

    def _fresh_int(self) -> int:
        i = self.next_loc_int
        self.next_loc_int += 1
        return i

    def _fresh_bytes(self) -> int:
        i = self.next_loc_bytes
        self.next_loc_bytes += 1
        return i

    def lower_i(self, e: dict[str, Any], env: dict[str, tuple[str, str]]) -> str:
        """Lower an integer/boolean C AST expression to a Lean `CExtIExpr` string.
        `env` maps C variable name -> ('i'|'b', lean_expr_or_none) — actually ('i'|'b', lean_term).
        """
        k = e['kind']
        if k == 'int':
            return f'CExtIExpr.litInt {_lint(e["value"])}'
        if k == 'state_var':
            return f'CExtIExpr.stateVar {e["slot"]}'
        if k == 'ev_i64':
            return f'CExtIExpr.evInt {e["slot"]}'
        if k == 'var':
            name = e['name']
            if name not in env or env[name][0] != 'i':
                raise ValueError(f'Expected int var in env, got {name!r}: {env.get(name)}')
            return env[name][1]
        if k == 'bytes_len':
            return f'CExtIExpr.bytesLen ({self.lower_b(e["arg"], env)})'
        if k == 'unary':
            if e['op'] == 'not':
                return f'CExtIExpr.notE ({self.lower_i(e["arg"], env)})'
            if e['op'] == 'neg':
                return f'CExtIExpr.negE ({self.lower_i(e["arg"], env)})'
            raise ValueError(f'Unsupported ext unary op: {e}')
        if k == 'binop':
            op_map = {
                'add': 'addE', 'sub': 'subE', 'eq': 'eqE', 'ne': 'neE',
                'lt': 'ltE', 'le': 'leE', 'gt': 'gtE', 'ge': 'geE',
                'and': 'andE', 'or': 'orE',
            }
            if e['op'] not in op_map:
                raise ValueError(f'Unsupported ext binop: {e}')
            return f'CExtIExpr.{op_map[e["op"]]} ({self.lower_i(e["lhs"], env)}) ({self.lower_i(e["rhs"], env)})'
        if k == 'ite':
            return f'CExtIExpr.iteE ({self.lower_i(e["cond"], env)}) ({self.lower_i(e["then"], env)}) ({self.lower_i(e["else"], env)})'
        if k == 'slice_eq':
            return f'CExtIExpr.sliceEq ({self.lower_b(e["lhs"], env)}) ({self.lower_b(e["rhs"], env)})'
        if k == 'rt_arith':
            op = e['op']
            cert = bool(e.get('certified'))
            if op == 'add':
                ctor = 'rtAddCert' if cert else 'rtAdd'
            elif op == 'sub':
                ctor = 'rtSubCert' if cert else 'rtSub'
            else:
                raise ValueError(f'Unsupported ext rt_arith op: {e}')
            return f'CExtIExpr.{ctor} ({self.lower_i(e["lhs"], env)}) ({self.lower_i(e["rhs"], env)})'
        if k == 'rt_len_cap':
            return f'CExtIExpr.rtLenCap ({self.lower_i(e["arg"], env)})'
        if k == 'rt_csum':
            parts = ', '.join(self.lower_b(p, env) for p in e['parts'])
            return f'CExtIExpr.rtCsumv [{parts}]'
        if k == 'helper_call':
            cal = e['callee']
            h = self.helpers[cal]
            sub_env = dict(env)
            for pname, aexpr in zip(h['params'], e['args']):
                if pname in ('m', 'ev', 'rt'):
                    continue
                raise ValueError(f'Unexpected helper param {pname!r} in {cal}')
            body_l = self.lower_i(h['expr'], sub_env)
            if h['memo_slot'] is not None:
                return f'CExtIExpr.memoI {h["memo_slot"]} ({body_l})'
            return body_l
        raise ValueError(f'Unsupported ext int expr: {e}')

    def _is_bytes_expr(self, e: dict[str, Any], env: dict[str, tuple[str, str]]) -> bool:
        k = e['kind']
        if k in ('ev_bytes', 'bvar', 'bytes_empty', 'lit_bytes', 'byte_array_lit', 'rt_slice', 'rt_concat', 'pack8', 'pack16', 'pack32'):
            return True
        if k == 'var':
            return e['name'] in env and env[e['name']][0] == 'b'
        if k == 'ite':
            return self._is_bytes_expr(e['then'], env)
        if k == 'helper_call':
            return self._is_bytes_expr(self.helpers[e['callee']]['expr'], env)
        return False

    def lower_b(self, e: dict[str, Any], env: dict[str, tuple[str, str]]) -> str:
        k = e['kind']
        if k == 'bytes_empty':
            return 'CExtBExpr.litBytes ([] : Bytes)'
        if k == 'lit_bytes':
            return f'CExtBExpr.litBytes {_lbytes(self.byte_lits[e["name"]][:e["len"]])}'
        if k == 'bvar':
            return f'CExtBExpr.bvar {e["slot"]}'
        if k == 'ev_bytes':
            return f'CExtBExpr.evBytes {e["slot"]}'
        if k == 'var':
            name = e['name']
            if name not in env or env[name][0] != 'b':
                raise ValueError(f'Expected bytes var in env, got {name!r}: {env.get(name)}')
            return env[name][1]
        if k == 'ite':
            return f'CExtBExpr.iteB ({self.lower_i(e["cond"], env)}) ({self.lower_b(e["then"], env)}) ({self.lower_b(e["else"], env)})'
        if k == 'rt_slice':
            return f'CExtBExpr.rtSlice ({self.lower_b(e["arg"], env)}) ({self.lower_i(e["offset"], env)}) ({self.lower_i(e["count"], env)})'
        if k == 'rt_concat':
            parts = ', '.join(self.lower_b(p, env) for p in e['parts'])
            return f'CExtBExpr.rtConcatv [{parts}]'
        if k in ('pack8', 'pack16', 'pack32'):
            return f'CExtBExpr.{k} ({self.lower_i(e["arg"], env)})'
        if k == 'byte_array_lit':
            elems_l = []
            for el in e['elements']:
                if el['kind'] == 'byte_const':
                    elems_l.append(f'(CExtIExpr.litInt {el["value"]}, 0)')
                elif el['kind'] == 'byte_extract':
                    elems_l.append(f'({self.lower_i(el["expr"], env)}, {el["shift"]})')
                else:
                    raise ValueError(f'Unsupported byte_array_lit elem: {el}')
            return f'CExtBExpr.packParts [{", ".join(elems_l)}]'
        if k == 'helper_call':
            cal = e['callee']
            h = self.helpers[cal]
            return self.lower_b(h['expr'], dict(env))
        raise ValueError(f'Unsupported ext bytes expr: {e}')

    def _lower_push_msg(self, push_fn: str, args: list[dict[str, Any]], env: dict[str, tuple[str, str]]) -> str:
        pm = self.push_msgs[push_fn]
        f_strs = []
        for fspec in pm['fields']:
            slot = fspec['slot']
            aexpr = args[slot]
            if fspec['ctor'] == 'fsa_rt_pe_bytes':
                f_strs.append(f'CExtFieldExpr.bVal ({self.lower_b(aexpr, env)})')
            else:
                f_strs.append(f'CExtFieldExpr.iVal ({self.lower_i(aexpr, env)})')
        return f'CExtStmt.pushEmit {pm["msg_id"]} [{", ".join(f_strs)}]'

    def lower_action(self, stmts: list[dict[str, Any]]) -> str:
        self.next_loc_int = 0
        self.next_loc_bytes = 0
        out: list[str] = []
        for st in stmts:
            sk = st['kind']
            if sk == 'assign_svar':
                out.append(f'CExtStmt.assignSVar {st["slot"]} ({self.lower_i(st["value"], {})})')
            elif sk == 'assign_bvar':
                out.append(f'CExtStmt.assignBVar {st["slot"]} ({self.lower_b(st["value"], {})})')
            elif sk == 'emit_block':
                blk_env: dict[str, tuple[str, str]] = {}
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
                    et_env: dict[str, tuple[str, str]] = {}
                    # Bind template params (skip m, ev, ec)
                    p_idx = 0
                    for pn in et['params']:
                        if pn in ('m', 'ev', 'ec'):
                            continue
                        aexpr = call['args'][p_idx]
                        p_idx += 1
                        if self._is_bytes_expr(aexpr, blk_env):
                            et_env[pn] = ('b', self.lower_b(aexpr, blk_env))
                        else:
                            et_env[pn] = ('i', self.lower_i(aexpr, blk_env))
                    # Lower etmpl locals sequentially into letInt/letBytes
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
                raise ValueError(f'Unsupported ext action stmt: {st}')
        return '[' + ', '.join(out) + ']'


def _macro_int(macros: dict[str, Any], key: str, default: int = 0) -> int:
    v = macros.get(key)
    if v is None or v == 'UNDEFINED':
        return default
    return int(v)


def _render_ext_c_module_def(tag: str, parsed: dict[str, Any]) -> str:
    pfx_u = parsed['module_prefix'].upper()
    m = parsed['build_config']['macros']
    sa = _macro_int(m, 'FSA_STRICT', 0) != 0
    cc = _macro_int(m, f'{pfx_u}_CHECK_CONFLICTS', 0) != 0
    rb = _macro_int(m, f'{pfx_u}_ATOMIC_ROLLBACK', 0) != 0
    ci = _macro_int(m, f'{pfx_u}_CHECK_INVARIANTS', 0) != 0
    tb = parsed['tables']
    pb = parsed['parsed_bodies']
    low = _ExtLowerer(parsed)

    invs = [low.lower_i(inv, {}) for inv in (pb['check_inv_err'] or [])]
    guards = [low.lower_i(pb['eval_guard']['guards'][i], {}) for i in sorted(pb['eval_guard']['guards'])]
    actions = [low.lower_action(pb['run_action']['actions'][i]) for i in sorted(pb['run_action']['actions'])]
    bvar_caps = pb['bvar_caps']
    byte_cap = _macro_int(m, f'{pfx_u}_BYTE_CAP', 6600)
    ev_kinds = [row[:tb['event_nfields'][ei]] for ei, row in enumerate(tb.get('event_kinds', []))]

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
        f'}}',
        '',
    ])


def _extract_approved_expr_names(approved_src: str) -> list[str]:
    return re.findall(r'^def\s+(e\d+|rule_\d+)\b', approved_src, re.MULTILINE)


def _action_cap_risk_ops(action_stmts: list[dict[str, Any]], pb: dict[str, Any]) -> set[str]:
    """Return the subset of `{'rt_len_cap', 'rt_concat', 'rt_csum'}` reachable from an action
    (including called `etmpl`s and `expr_helpers`)."""
    etmpls = pb.get('etmpls', {})
    helpers = pb.get('expr_helpers', {})
    seen: set[str] = set()
    ops: set[str] = set()

    def _walk(x: Any) -> None:
        if isinstance(x, dict):
            k = x.get('kind')
            if k in ('rt_len_cap', 'rt_concat', 'rt_csum'):
                ops.add(k)
                for v in x.values():
                    _walk(v)
                return
            if k == 'call_etmpl':
                cal = x.get('callee')
                if cal in etmpls and f'et:{cal}' not in seen:
                    seen.add(f'et:{cal}')
                    _walk(etmpls[cal])
            if k == 'helper_call':
                cal = x.get('callee')
                if cal in helpers and f'h:{cal}' not in seen:
                    seen.add(f'h:{cal}')
                    _walk(helpers[cal])
            for v in x.values():
                _walk(v)
        elif isinstance(x, list):
            for v in x:
                _walk(v)
    _walk(action_stmts)
    return ops


def _action_has_byte_cap_risk(action_stmts: list[dict[str, Any]], pb: dict[str, Any]) -> bool:
    """Detect whether an action (including called `etmpl`s and `expr_helpers`) calls
    `rt_len_cap`, `rt_concat`, or `rt_csum` (may return `-FSA_ERR_BYTE_CAP`)."""
    return bool(_action_cap_risk_ops(action_stmts, pb))


def _collect_pack_nonneg_check_note(model: dict[str, Any]) -> list[dict[str, Any]]:
    return [
        {
            'rule_index': i,
            'rule_id': r['id'],
            'reason': 'byte_cap check on payload/pseudo-header length; returns -FSA_ERR_BYTE_CAP with zero emits (atomic rollback when ATOMIC_ROLLBACK=1)',
        }
        for i, r in enumerate(model.get('transitions', []))
        if 'bytes_internet_checksum16' in json.dumps(r.get('actions', []))
        or 'bytes_concat' in json.dumps(r.get('actions', []))
    ]


def _render_ext_lean_proof_file(
    *,
    model: dict[str, Any],
    approved_src: str,
    modes: list[str],
    parsed_by_mode: dict[str, dict[str, Any]],
) -> tuple[str, list[str]]:
    """Generate decomposed per-rule Lean 4.35.0 proofs for a timer-free extended byte/emit module."""
    ref_mode = modes[0]
    ref_parsed = parsed_by_mode[ref_mode]
    pb = ref_parsed['parsed_bodies']
    tb = ref_parsed['tables']
    pfx_u = ref_parsed['module_prefix'].upper()
    byte_cap = _macro_int(ref_parsed['build_config']['macros'], f'{pfx_u}_BYTE_CAP', 6600)
    bvar_caps: list[int] = pb['bvar_caps']

    # Build variable slot mapping: global IR slot (from model['variables'] order) vs C separate svar/bvar slots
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

    # Event kind matrix (0=int, 3=bytes)
    ev_kinds = [row[:tb['event_nfields'][ei]] for ei, row in enumerate(tb.get('event_kinds', []))]
    ev_nfields = tb.get('event_nfields', [])

    # Build state relation clauses
    sv_clauses = ' ∧ '.join(
        f'(c.svars {ci} = s.values.integers {gi} ∧ inI64 (c.svars {ci}))'
        for ci, gi in enumerate(svar_ir_slots)
    ) or 'True'
    bv_clauses = ' ∧ '.join(
        f'(c.bvars {ci} = s.values.buffers {gi} ∧ (c.bvars {ci}).length ≤ {bvar_caps[ci]})'
        for ci, gi in enumerate(bvar_ir_slots)
    ) or 'True'

    # Per-event `argsMatchesIR` clauses
    def _ev_match_body(ei: int) -> str:
        kinds = ev_kinds[ei]
        parts = [f'args.length = {len(kinds)}']
        for fi, fk in enumerate(kinds):
            if fk == 0:
                parts.append(f'args[{fi}]? = some (.int (vals.integers {fi})) ∧ inI64 (vals.integers {fi})')
            elif fk == 3:
                parts.append(f'args[{fi}]? = some (.bytes (vals.buffers {fi})) ∧ (vals.buffers {fi}).length ≤ {byte_cap}')
            else:
                parts.append(f'False')
        return ' ∧ '.join(parts)

    ev_match_arms = '\n'.join(
        f'  | {ei} => {_ev_match_body(ei)}' for ei in range(num_events)
    )

    lines: list[str] = [
        'import Foundation',
        'import ValueOps',
        'import TypedIR',
        'import TypedMachine',
        'import BatchMachine',
        'import BatchTotality',
        'import TVRuntime',
        'import TVExtCore',
        'import Approved',
        'import CArtifact',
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
        'set_option linter.unusedVariables false',
        'set_option linter.unusedSimpArgs false',
        'set_option maxHeartbeats 800000',
        '',
        'private theorem equalValue_int_eq (a b : Int) :',
        '    equalValue .integer a b = true ↔ a = b := by simp [equalValue]',
        'private theorem equalValue_int_ne (a b : Int) :',
        '    equalValue .integer a b = false ↔ a ≠ b := by simp [equalValue]',
        'private theorem equalValue_oct_eq (a b : Bytes) :',
        '    equalValue .octets a b = true ↔ a = b := by simp [equalValue]',
        'private theorem equalValue_oct_ne (a b : Bytes) :',
        '    equalValue .octets a b = false ↔ a ≠ b := by simp [equalValue]',
        'private theorem eval_boolAnd_true (a b : Expr .boolean) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.boolAnd a b) ctx) true) ↔',
        '    (@Eq Bool (TypedIR.eval a ctx) true ∧ @Eq Bool (TypedIR.eval b ctx) true) := by',
        '  simp [TypedIR.eval, Bool.and_eq_true]',
        'private theorem eval_boolAnd_false (a b : Expr .boolean) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.boolAnd a b) ctx) false) ↔',
        '    (@Eq Bool (TypedIR.eval a ctx) false ∨ @Eq Bool (TypedIR.eval b ctx) false) := by',
        '  simp only [TypedIR.eval]; cases (TypedIR.eval a ctx : Bool) <;> simp',
        'private theorem eval_boolOr_true (a b : Expr .boolean) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.boolOr a b) ctx) true) ↔',
        '    (@Eq Bool (TypedIR.eval a ctx) true ∨ @Eq Bool (TypedIR.eval b ctx) true) := by',
        '  simp [TypedIR.eval, Bool.or_eq_true]',
        'private theorem eval_boolOr_false (a b : Expr .boolean) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.boolOr a b) ctx) false) ↔',
        '    (@Eq Bool (TypedIR.eval a ctx) false ∧ @Eq Bool (TypedIR.eval b ctx) false) := by',
        '  simp [TypedIR.eval, Bool.or_eq_false_iff]',
        'private theorem eval_boolNot_true (a : Expr .boolean) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.boolNot a) ctx) true) ↔ @Eq Bool (TypedIR.eval a ctx) false := by',
        '  simp [TypedIR.eval]',
        'private theorem eval_boolNot_false (a : Expr .boolean) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.boolNot a) ctx) false) ↔ @Eq Bool (TypedIR.eval a ctx) true := by',
        '  simp [TypedIR.eval]',
        'private theorem eval_implies_true (a b : Expr .boolean) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.implies a b) ctx) true) ↔',
        '    (@Eq Bool (TypedIR.eval a ctx) false ∨ @Eq Bool (TypedIR.eval b ctx) true) := by',
        '  simp [TypedIR.eval, Bool.or_eq_true]',
        'private theorem eval_intLe_true (a b : Expr .integer) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.intLe a b) ctx) true) ↔',
        '    ((TypedIR.eval a ctx : Int) ≤ (TypedIR.eval b ctx : Int)) := by',
        '  simp [TypedIR.eval]',
        'private theorem eval_intLe_false (a b : Expr .integer) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.intLe a b) ctx) false) ↔',
        '    ¬ ((TypedIR.eval a ctx : Int) ≤ (TypedIR.eval b ctx : Int)) := by',
        '  simp [TypedIR.eval]',
        'private theorem eval_intGe_true (a b : Expr .integer) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.intGe a b) ctx) true) ↔',
        '    ((TypedIR.eval a ctx : Int) ≥ (TypedIR.eval b ctx : Int)) := by',
        '  simp [TypedIR.eval]',
        'private theorem eval_intGe_false (a b : Expr .integer) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.intGe a b) ctx) false) ↔',
        '    ¬ ((TypedIR.eval a ctx : Int) ≥ (TypedIR.eval b ctx : Int)) := by',
        '  simp [TypedIR.eval]',
        'private theorem eval_equal_int_true (a b : Expr .integer) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.equal .integer a b) ctx) true) ↔',
        '    ((TypedIR.eval a ctx : Int) = (TypedIR.eval b ctx : Int)) := by',
        '  simp [TypedIR.eval, equalValue]',
        'private theorem eval_equal_int_false (a b : Expr .integer) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.equal .integer a b) ctx) false) ↔',
        '    ((TypedIR.eval a ctx : Int) ≠ (TypedIR.eval b ctx : Int)) := by',
        '  simp [TypedIR.eval, equalValue]',
        'private theorem eval_notEqual_int_true (a b : Expr .integer) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.notEqual .integer a b) ctx) true) ↔',
        '    ((TypedIR.eval a ctx : Int) ≠ (TypedIR.eval b ctx : Int)) := by',
        '  simp [TypedIR.eval, equalValue]',
        'private theorem eval_notEqual_int_false (a b : Expr .integer) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.notEqual .integer a b) ctx) false) ↔',
        '    ((TypedIR.eval a ctx : Int) = (TypedIR.eval b ctx : Int)) := by',
        '  simp [TypedIR.eval, equalValue]',
        'private theorem eval_equal_oct_true (a b : Expr .octets) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.equal .octets a b) ctx) true) ↔',
        '    ((TypedIR.eval a ctx : Bytes) = (TypedIR.eval b ctx : Bytes)) := by',
        '  simp [TypedIR.eval, equalValue]',
        'private theorem eval_equal_oct_false (a b : Expr .octets) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.equal .octets a b) ctx) false) ↔',
        '    ((TypedIR.eval a ctx : Bytes) ≠ (TypedIR.eval b ctx : Bytes)) := by',
        '  simp [TypedIR.eval, equalValue]',
        'private theorem eval_notEqual_oct_true (a b : Expr .octets) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.notEqual .octets a b) ctx) true) ↔',
        '    ((TypedIR.eval a ctx : Bytes) ≠ (TypedIR.eval b ctx : Bytes)) := by',
        '  simp [TypedIR.eval, equalValue]',
        'private theorem eval_notEqual_oct_false (a b : Expr .octets) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.notEqual .octets a b) ctx) false) ↔',
        '    ((TypedIR.eval a ctx : Bytes) = (TypedIR.eval b ctx : Bytes)) := by',
        '  simp [TypedIR.eval, equalValue]',
        'private theorem eval_equal_bool_true (a b : Expr .boolean) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.equal .boolean a b) ctx) true) ↔',
        '    ((TypedIR.eval a ctx : Bool) = (TypedIR.eval b ctx : Bool)) := by',
        '  simp [TypedIR.eval, equalValue]',
        'private theorem eval_equal_bool_false (a b : Expr .boolean) (ctx : Context) :',
        '    (@Eq Bool (TypedIR.eval (.equal .boolean a b) ctx) false) ↔',
        '    ((TypedIR.eval a ctx : Bool) ≠ (TypedIR.eval b ctx : Bool)) := by',
        '  simp [TypedIR.eval, equalValue]',
        'private theorem of_decide_eq_true_p {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h',
        'private theorem of_decide_eq_false_p {p : Prop} [Decidable p] (h : decide p = false) : ¬p := of_decide_eq_false h',
        '@[simp] private theorem bind_ite_option {α β : Type} (p : Prop) [Decidable p] (a b : Option α) (f : α → Option β) :',
        '    Option.bind (if p then a else b) f = if p then Option.bind a f else Option.bind b f := by split <;> rfl',
        '@[simp] private theorem ite_ne_zero_one_zero (p : Prop) [Decidable p] : ((if p then (1 : Int) else 0) ≠ 0) ↔ p := by by_cases hp : p <;> simp [hp]',
        '@[simp] private theorem ite_eq_zero_one_zero (p : Prop) [Decidable p] : ((if p then (1 : Int) else 0) = 0) ↔ ¬ p := by by_cases hp : p <;> simp [hp]',
        '@[simp] private theorem ite_bne_zero_one_zero (p : Prop) [Decidable p] : ((if p then (1 : Int) else 0) != 0) = decide p := by by_cases hp : p <;> simp [hp]',
        '@[simp] private theorem ite_beq_zero_one_zero (p : Prop) [Decidable p] : ((if p then (1 : Int) else 0) == 0) = !decide p := by by_cases hp : p <;> simp [hp]',
        'private theorem advance_no_timers (s : Snapshot) (nowMs : Int) (ht : s.timers = []) (hle : s.now ≤ nowMs) :',
        '    advance Approved.model s nowMs = .ok { after := { s with now := nowMs }, trace := [] } := by',
        '  unfold advance',
        '  have hnotlt : ¬ nowMs < s.now := by omega',
        '  have hwt : WellTimed s := by unfold WellTimed; simp [ht]',
        '  simp only [hnotlt, ↓reduceDIte]',
        '  rw [dite_eq_left hwt]',
        '  unfold advanceAux',
        '  split',
        '  · rfl',
        '  · rename_i entry hnext',
        '    simp [nextTimer, ht] at hnext',
        '',
        'private theorem ite_true_of {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) :',
        '    (if p then a else b) = a := by',
        '  split',
        '  · rfl',
        '  · contradiction',
        'private theorem ite_some_eq {α : Type} (p : Prop) [Decidable p] (a b : α) :',
        '    (if p then some a else some b) = some (if p then a else b) := by split <;> rfl',
        'private theorem ite_pair_eq {α β : Type} (p : Prop) [Decidable p] (a b : α) (c d : β) :',
        '    (if p then (a, c) else (b, d)) = (if p then a else b, if p then c else d) := by split <;> rfl',
        'private theorem eq_some_tuple_ite_cases {α β : Type} {x : Option (α × β)} {p : Prop} [Decidable p]',
        '    {a b : α} {rest : β} (h : x = some (if p then a else b, rest)) :',
        '    (p ∧ x = some (a, rest)) ∨ (¬ p ∧ x = some (b, rest)) := by',
        '  by_cases hp : p',
        '  · left; exact ⟨hp, by simpa [hp] using h⟩',
        '  · right; exact ⟨hp, by simpa [hp] using h⟩',
        'private theorem eq_ite_cases {α : Type} {x : α} {p : Prop} [Decidable p] {a b : α}',
        '    (h : x = if p then a else b) : (p ∧ x = a) ∨ (¬ p ∧ x = b) := by',
        '  by_cases hp : p',
        '  · left; exact ⟨hp, by simpa [hp] using h⟩',
        '  · right; exact ⟨hp, by simpa [hp] using h⟩',
        'private theorem eq_cap_of_ne_zero {e : Int} (h : e = 0 ∨ e = FSA_ERR_BYTE_CAP) (hne : ¬ e = 0) :',
        '    e = FSA_ERR_BYTE_CAP := by',
        '  rcases h with rfl | rfl',
        '  · exact False.elim (hne rfl)',
        '  · rfl',
        'private theorem fsaSliceSub_ok_zero (cap : Nat) (bs : Bytes) (off cnt : Int) (h : bs.length ≤ cap) :',
        '    fsaSliceSub cap bs off cnt 0 = (byteSlice bs off cnt, 0) := by',
        '  simpa [FSA_OK] using fsaSliceSub_eq_byteSlice cap bs off cnt h',
        'private theorem fsaAssignBvar_ok_zero (cap : Nat) (old bs : Bytes) (h : bs.length ≤ cap) :',
        '    fsaAssignBvar cap old bs 0 = (bs, 0) := by',
        '  simpa [FSA_OK] using fsaAssignBvar_ok cap old bs h',
        *[
            f'private theorem byteSlice_len_le_{cap} (bs : Bytes) (off : Int) : (byteSlice bs off {cap}).length ≤ {cap} := by unfold byteSlice; simp [List.length_take, Nat.min_le_left]'
            for cap in sorted(set(bvar_caps))
        ],
        'private theorem fsaLenCap_nonneg (cap : Nat) (n err : Int) (hn : 0 ≤ n) : 0 ≤ (fsaLenCap cap n err).1 := by',
        '  unfold fsaLenCap; split; · simp',
        '  · split; · simp',
        '    · exact hn',
        'private theorem fsaChecksum16v_nonneg (cap : Nat) (ps : List Bytes) (err : Int) : 0 ≤ (fsaChecksum16v cap ps err).1 := by',
        '  unfold fsaChecksum16v; split; · simp',
        '  · dsimp only; split; · simp',
        '    · exact (ValueOps.checksum_range _).1',
        'private theorem ite_nonneg {p : Prop} [Decidable p] {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :',
        '    0 ≤ (if p then a else b) := by split <;> assumption',
        'private theorem fsaPack16_csum_ite (bs : Bytes) :',
        '    fsaPack16 (if ValueOps.checksum bs = 0 then (65535 : Int) else ValueOps.checksum bs) =',
        '    ValueOps.pack16 (if ValueOps.checksum bs = 0 then (65535 : Int) else ValueOps.checksum bs) :=',
        '  fsaPack16_eq_pack16 _ (ite_nonneg (show (0 : Int) ≤ 65535 by decide) (ValueOps.checksum_range bs).1)',
        'private theorem ite_int_ne_zero_iff (p : Prop) [Decidable p] :',
        '    ((if p then (1 : Int) else 0) = 0) = ¬ p := by by_cases h : p <;> simp [h]',
        'private theorem ite_int_eq_zero_iff (p : Prop) [Decidable p] :',
        '    (¬ (if p then (1 : Int) else 0) = 0) = p := by by_cases h : p <;> simp [h]',
        'private theorem ite_not_and_zero (p q : Prop) [Decidable p] [Decidable q] :',
        '    (¬ (if ¬ (if p then (1 : Int) else 0) = 0 then (0 : Int) else if (if q then (1 : Int) else 0) = 0 then 1 else 0) = 0) = (¬ p ∧ ¬ q) := by',
        '  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]',
        'private theorem ite_not_ite_zero (p q : Prop) [Decidable p] [Decidable q] :',
        '    (¬ (if ¬ ¬ p then (0 : Int) else if ¬ q then 1 else 0) = 0) = (¬ p ∧ ¬ q) := by',
        '  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]',
        'private theorem decide_eq_false_and_eq_false (p q : Prop) [Decidable p] [Decidable q] :',
        '    (decide p = false ∧ decide q = false) = (¬ p ∧ ¬ q) := by',
        '  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]',
        'private theorem eq_zero_of_not_ite (p : Prop) [Decidable p] {α : Type} (a b : α) :',
        '    (if decide p = true then a else b) = (if p then a else b) := by by_cases h : p <;> simp [h]',
        'private theorem pack16_len (v : Int) : (ValueOps.pack16 v).length = 2 := by unfold ValueOps.pack16; rfl',
        'private theorem pack8_len (v : Int) : (ValueOps.pack8 v).length = 1 := by unfold ValueOps.pack8; rfl',
        'private theorem pack32_len (v : Int) : (ValueOps.pack32 v).length = 4 := by unfold ValueOps.pack32; rfl',
        'private theorem list_append_eq {α : Type} (a b : List α) : List.append a b = a ++ b := rfl',
        'private theorem nat_add_const_pull (a b n : Nat) : a + (n + b) = (a + b) + n := by omega',
        'private theorem nat_add_const_pull2 (a b n : Nat) : a + (b + n) = (a + b) + n := by omega',
        'private theorem nat_add_const_pull3 (a b n : Nat) : (n + a) + b = (a + b) + n := by omega',
        'private theorem nat_add_const_pull4 (a b n : Nat) : (a + n) + b = (a + b) + n := by omega',
        'private theorem pow8_int : (Int.ofNat (2 ^ 8)) = 256 := rfl',
        'private theorem pow0_int : (Int.ofNat (2 ^ 0)) = 1 := rfl',
        'private theorem pow8_natcast : ((2 ^ 8 : Nat) : Int) = 256 := rfl',
        'private theorem pow0_natcast : ((2 ^ 0 : Nat) : Int) = 1 := rfl',
        'private theorem int_ediv_natcast_one (x : Int) : x / ((1 : Nat) : Int) = x := Int.ediv_one x',
        'private theorem int_toNat_lit (n : Nat) : Int.toNat (OfNat.ofNat n) = n := by cases n <;> rfl',
        'private theorem fsaLenCap_err_cases (cap : Nat) (n : Int) :',
        '    (fsaLenCap cap n 0).2 = 0 ∨ (fsaLenCap cap n 0).2 = FSA_ERR_BYTE_CAP := by',
        '  unfold fsaLenCap; simp only [FSA_OK, ne_eq, not_true_eq_false, ↓reduceIte]; split <;> simp',
        'private theorem fsaChecksum16v_err_cases (cap : Nat) (ps : List Bytes) (e : Int)',
        '    (he : e = 0 ∨ e = FSA_ERR_BYTE_CAP) :',
        '    (fsaChecksum16v cap ps e).2 = 0 ∨ (fsaChecksum16v cap ps e).2 = FSA_ERR_BYTE_CAP := by',
        '  rcases he with rfl | rfl',
        '  · unfold fsaChecksum16v; simp only [FSA_OK, ne_eq, not_true_eq_false, ↓reduceIte]; split <;> simp',
        '  · unfold fsaChecksum16v; simp [FSA_OK, FSA_ERR_BYTE_CAP]',
        'private theorem fsaConcatv_err_cases (cap : Nat) (ps : List Bytes) (e : Int)',
        '    (he : e = 0 ∨ e = FSA_ERR_BYTE_CAP) :',
        '    (fsaConcatv cap ps e).2 = 0 ∨ (fsaConcatv cap ps e).2 = FSA_ERR_BYTE_CAP := by',
        '  rcases he with rfl | rfl',
        '  · unfold fsaConcatv; simp only [FSA_OK, ne_eq, not_true_eq_false, ↓reduceIte]; split <;> simp',
        '  · unfold fsaConcatv; simp [FSA_OK, FSA_ERR_BYTE_CAP]',
        'private theorem fsaLenCap_eq_of_snd_zero (cap : Nat) (n err : Int) (h : (fsaLenCap cap n err).2 = 0) :',
        '    err = 0 ∧ (fsaLenCap cap n err).1 = n := by',
        '  unfold fsaLenCap at h ⊢',
        '  by_cases he : err ≠ FSA_OK',
        '  · simp [he] at h; simp [FSA_OK] at he; exact False.elim (he h)',
        '  · have herr : err = 0 := by simp [FSA_OK] at he; exact he',
        '    subst herr; simp only [FSA_OK, ne_eq, not_true_eq_false, ↓reduceIte] at h ⊢',
        '    by_cases hgt : n > Int.ofNat cap',
        '    · simp only [hgt, ↓reduceIte] at h; simp [FSA_ERR_BYTE_CAP] at h',
        '    · simp only [hgt, ↓reduceIte]; exact ⟨trivial, trivial⟩',
        'private theorem fsaChecksum16v_eq_of_snd_zero (cap : Nat) (ps : List Bytes) (err : Int) (h : (fsaChecksum16v cap ps err).2 = 0) :',
        '    err = 0 ∧ (fsaChecksum16v cap ps err).1 = ValueOps.checksum ps.flatten := by',
        '  unfold fsaChecksum16v at h ⊢',
        '  by_cases he : err ≠ FSA_OK',
        '  · simp [he] at h; simp [FSA_OK] at he; exact False.elim (he h)',
        '  · have herr : err = 0 := by simp [FSA_OK] at he; exact he',
        '    subst herr; simp only [FSA_OK, ne_eq, not_true_eq_false, ↓reduceIte] at h ⊢',
        '    by_cases hgt : ps.flatten.length > cap',
        '    · simp only [hgt, ↓reduceIte] at h; simp [FSA_ERR_BYTE_CAP] at h',
        '    · simp only [hgt, ↓reduceIte]; exact ⟨trivial, trivial⟩',
        'private theorem fsaConcatv_eq_of_snd_zero (cap : Nat) (ps : List Bytes) (err : Int) (h : (fsaConcatv cap ps err).2 = 0) :',
        '    err = 0 ∧ (fsaConcatv cap ps err).1 = ps.flatten := by',
        '  unfold fsaConcatv at h ⊢',
        '  by_cases he : err ≠ FSA_OK',
        '  · simp [he] at h; simp [FSA_OK] at he; exact False.elim (he h)',
        '  · have herr : err = 0 := by simp [FSA_OK] at he; exact he',
        '    subst herr; simp only [FSA_OK, ne_eq, not_true_eq_false, ↓reduceIte] at h ⊢',
        '    by_cases hgt : ps.flatten.length > cap',
        '    · simp only [hgt, ↓reduceIte] at h; simp [FSA_ERR_BYTE_CAP] at h',
        '    · simp only [hgt, ↓reduceIte]; exact ⟨trivial, trivial⟩',
        'private theorem invariantsHold_of_fire_ok (s : Snapshot) (ev : Nat) (fields : TypedIR.Values) (t : Transition)',
        '    (h : fire Approved.model s ev fields none = .ok t) :',
        '    invariantsHold Approved.model t.after = true := by',
        '  unfold fire at h',
        '  cases hen : enabled Approved.model s ev fields with',
        '  | nil => simp [hen] at h',
        '  | cons r rest =>',
        '    cases rest with',
        '    | nil =>',
        '      simp only [hen] at h',
        '      unfold runRule at h',
        '      cases hw : work r.actions (withoutFiring s none) fields [] with',
        '      | error e => simp [hw] at h',
        '      | ok p =>',
        '        simp only [hw] at h',
        '        split at h',
        '        · injection h with ht; subst ht; assumption',
        '        · simp at h',
        '    | cons _ _ => simp [hen] at h',
        '',
        'private theorem work_no_timer_preserves_nil (acts : List Action) (s s\' : Snapshot)',
        '    (fields : TypedIR.Values) (em em\' : List TypedMachine.Message)',
        '    (hnt : ∀ a ∈ acts, match a with | .arm .. => False | .cancel .. => False | _ => True)',
        '    (ht : s.timers = [])',
        '    (hw : work acts s fields em = .ok (s\', em\')) :',
        '    s\'.timers = [] := by',
        '  induction acts generalizing s em with',
        '  | nil => simp [work] at hw; rcases hw with ⟨rfl, _⟩; exact ht',
        '  | cons a rest ih =>',
        '    have ha := hnt a (by simp)',
        '    have hr : ∀ x ∈ rest, match x with | .arm .. => False | .cancel .. => False | _ => True :=',
        '      fun x hx => hnt x (by simp [hx])',
        '    cases a with',
        '    | assign k sl expr =>',
        '      simp only [work] at hw',
        '      exact ih { s with values := setValue k sl (TypedMachine.eval s fields expr) s.values } em hr ht hw',
        '    | emit msg fes =>',
        '      simp only [work] at hw',
        '      exact ih s _ hr ht hw',
        '    | arm _ _ => exact False.elim ha',
        '    | cancel _ => exact False.elim ha',
        '',
        'private theorem work_preserves_now (acts : List Action) (s s\' : Snapshot)',
        '    (fields : TypedIR.Values) (em em\' : List TypedMachine.Message)',
        '    (hw : work acts s fields em = .ok (s\', em\')) :',
        '    s\'.now = s.now := by',
        '  induction acts generalizing s em with',
        '  | nil => simp [work] at hw; exact congrArg Snapshot.now hw.1.symm',
        '  | cons a rest ih =>',
        '    cases a with',
        '    | assign k sl expr => simp only [work] at hw; exact ih { s with values := setValue k sl (TypedMachine.eval s fields expr) s.values } em hw',
        '    | emit msg fes => simp only [work] at hw; exact ih s _ hw',
        '    | cancel t => simp only [work] at hw; exact (ih (cancelTimer s t) em hw).trans (by simp [cancelTimer])',
        '    | arm t d =>',
        '      simp only [work] at hw',
        '      cases ha : armTimer s t (TypedMachine.eval s fields d) with',
        '      | error _ => simp [ha] at hw',
        '      | ok s1 =>',
        '        simp only [ha] at hw',
        '        have hs1 : s1.now = s.now := by',
        '          unfold armTimer at ha; split at ha; · simp at ha',
        '          · injection ha with h; subst h; rfl',
        '        exact (ih s1 em hw).trans hs1',
        '',
        'private theorem admitted_of_fire_ok (s : Snapshot) (ev : Nat) (fields : TypedIR.Values) (t : Transition)',
        '    (ht_nil : s.timers = [])',
        '    (h : fire Approved.model s ev fields none = .ok t) :',
        '    Admitted Approved.model Approved.declaredStates Approved.declaredTimers t.after := by',
        '  have hinv := invariantsHold_of_fire_ok s ev fields t h',
        '  unfold fire at h',
        '  cases hen : enabled Approved.model s ev fields with',
        '  | nil => simp [hen] at h',
        '  | cons r rest =>',
        '    cases rest with',
        '    | nil =>',
        '      simp only [hen] at h',
        '      have hr_mem : r ∈ Approved.model.rules := by',
        '        have : r ∈ enabled Approved.model s ev fields := by simp [hen]',
        '        exact (List.mem_filter.mp this).1',
        '      unfold runRule at h',
        '      cases hw : work r.actions (withoutFiring s none) fields [] with',
        '      | error e => simp [hw] at h',
        '      | ok p =>',
        '        simp only [hw] at h',
        '        split at h',
        '        · injection h with ht_eq; subst ht_eq',
        '          have hno_tmr : ∀ a ∈ r.actions, match a with | .arm .. => False | .cancel .. => False | _ => True := by',
        f'            simp only [Approved.model, List.mem_cons, List.not_mem_nil, or_false] at hr_mem',
        f'            rcases hr_mem with ' + ' | '.join(f'rfl' for _ in range(len(rules))) + f' <;> simp [{", ".join(f"Approved.rule_{k}" for k in range(len(rules)))}]',
        '          have hst_mem : r.target ∈ Approved.declaredStates := by',
        f'            simp only [Approved.model, List.mem_cons, List.not_mem_nil, or_false] at hr_mem',
        f'            rcases hr_mem with ' + ' | '.join(f'rfl' for _ in range(len(rules))) + f' <;> simp [Approved.declaredStates, {", ".join(f"Approved.rule_{k}" for k in range(len(rules)))}]',
        '          have htmr_p : p.1.timers = [] := work_no_timer_preserves_nil r.actions (withoutFiring s none) p.1 fields [] p.2 hno_tmr (by simp [withoutFiring, ht_nil]) hw',
        '          exact ⟨hinv, hst_mem, by intro te hte; simp [htmr_p] at hte, by simp [WellTimed, htmr_p]⟩',
        '        · simp at h',
        '    | cons _ _ => simp [hen] at h',
        '',
        'private theorem admitted_of_dispatch_ok (s : Snapshot) (ev : Nat) (fields : TypedIR.Values) (nowMs : Int) (b : Batch)',
        '    (ht_nil : s.timers = []) (hle : s.now ≤ nowMs)',
        '    (hev_mem : ev ∈ Approved.model.externalEvents)',
        '    (hd : dispatch Approved.model s ev fields nowMs = .ok b) :',
        '    Admitted Approved.model Approved.declaredStates Approved.declaredTimers b.after := by',
        '  unfold dispatch at hd',
        '  have hadv := advance_no_timers s nowMs ht_nil hle',
        '  simp only [hev_mem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadv, external, ht_nil, nextTimer, List.foldl_nil, show ¬ nowMs < nowMs by omega] at hd',
        '  rw [← ht_nil] at hd',
        '  cases hf : fire Approved.model { s with now := nowMs } ev fields none with',
        '  | error e => simp [hf] at hd',
        '  | ok t =>',
        '    simp only [hf] at hd',
        '    injection hd with hb; subst hb',
        '    exact admitted_of_fire_ok { s with now := nowMs } ev fields t ht_nil hf',
        '',
        'private theorem dispatch_ok_ne_enabled_nil (s : Snapshot) (ev : Nat) (fields : TypedIR.Values) (nowMs : Int) (b : Batch)',
        '    (ht_nil : s.timers = []) (hle : s.now ≤ nowMs)',
        '    (hev_mem : ev ∈ Approved.model.externalEvents)',
        '    (hd : dispatch Approved.model s ev fields nowMs = .ok b)',
        '    (hen : enabled Approved.model { s with now := nowMs } ev fields = []) : False := by',
        '  unfold dispatch at hd',
        '  have hadv := advance_no_timers s nowMs ht_nil hle',
        '  simp only [hev_mem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadv, external, ht_nil, nextTimer, List.foldl_nil, show ¬ nowMs < nowMs by omega] at hd',
        '  rw [← ht_nil] at hd',
        '  simp only [fire, hen] at hd',
        '  cases hd',
        '',
        'private theorem fieldMatchesIR_eq {c1 c2 : CExtVal} {fv : TypedMachine.FieldValue}',
        '    (h1 : fieldMatchesIR c1 fv) (h2 : fieldMatchesIR c2 fv) : c1 = c2 := by',
        '  cases c1 <;> cases c2 <;> cases fv with | mk sl k v =>',
        '  cases k <;> simp [fieldMatchesIR] at h1 h2 ⊢ <;> exact h1.trans h2.symm',
        '',
        'private theorem emitMatchesIR_eq {e1 e2 : CEmit} {ie : TypedMachine.Message}',
        '    (h1 : emitMatchesIR e1 ie) (h2 : emitMatchesIR e2 ie) : e1 = e2 := by',
        '  rcases e1 with ⟨id1, fs1⟩; rcases e2 with ⟨id2, fs2⟩',
        '  rcases h1 with ⟨hid1, hlen1, hf1⟩; rcases h2 with ⟨hid2, hlen2, hf2⟩',
        '  have hid : id1 = id2 := hid1.trans hid2.symm',
        '  have hlen : fs1.length = fs2.length := hlen1.trans hlen2.symm',
        '  have hfs : fs1 = fs2 := by',
        '    apply List.ext_getElem hlen',
        '    intro i hi1 hi2',
        '    have hfi1 := hf1 i hi1',
        '    have hfi2 := hf2 i hi2',
        '    simp only [List.getElem?_eq_getElem hi1] at hfi1',
        '    simp only [List.getElem?_eq_getElem hi2] at hfi2',
        '    cases hie : ie.fields[i]? with',
        '    | none => simp [hie] at hfi1',
        '    | some fv =>',
        '      simp [hie] at hfi1 hfi2',
        '      exact fieldMatchesIR_eq hfi1 hfi2',
        '  cases hid; cases hfs; rfl',
        '',
        '',
        'def ExtStateRelM (c : CExtMachine) (s : Snapshot) : Prop :=',
        f'  c.state = s.state ∧ c.nowMs = s.now ∧ inI64 c.nowMs ∧ s.timers = [] ∧',
        f'  ({sv_clauses}) ∧ ({bv_clauses})',
        '',
        'def argsMatchesIR (ev : Nat) (args : List CExtVal) (vals : TypedIR.Values) : Prop :=',
        '  match ev with',
        ev_match_arms,
        '  | _ => False',
        '',
        'def emitsMatchIR (ces : List CEmit) (ies : List TypedMachine.Message) : Prop :=',
        '  ces.length = ies.length ∧',
        '  ∀ i, i < ces.length → match ces[i]?, ies[i]? with',
        '    | some ce, some ie => emitMatchesIR ce ie',
        '    | _, _ => False',
        '',
        'private theorem emitsMatchIR_eq {es1 es2 : List CEmit} {ies : List TypedMachine.Message}',
        '    (h1 : emitsMatchIR es1 ies) (h2 : emitsMatchIR es2 ies) : es1 = es2 := by',
        '  rcases h1 with ⟨hlen1, hf1⟩; rcases h2 with ⟨hlen2, hf2⟩',
        '  apply List.ext_getElem (hlen1.trans hlen2.symm)',
        '  intro i hi1 hi2',
        '  have hfi1 := hf1 i hi1; have hfi2 := hf2 i hi2',
        '  simp only [List.getElem?_eq_getElem hi1] at hfi1',
        '  simp only [List.getElem?_eq_getElem hi2] at hfi2',
        '  cases hie : ies[i]? with',
        '  | none => simp [hie] at hfi1',
        '  | some ie =>',
        '    simp [hie] at hfi1 hfi2',
        '    exact emitMatchesIR_eq hfi1 hfi2',
        '',
        'private theorem emitsMatchIR_append {c1 c2 : List CEmit} {i1 i2 : List TypedMachine.Message}',
        '    (h1 : emitsMatchIR c1 i1) (h2 : emitsMatchIR c2 i2) : emitsMatchIR (c1 ++ c2) (i1 ++ i2) := by',
        '  rcases h1 with ⟨hl1, hf1⟩; rcases h2 with ⟨hl2, hf2⟩',
        '  refine ⟨by simp [hl1, hl2], fun k hk => ?_⟩',
        '  by_cases hlt : k < c1.length',
        '  · have hlti : k < i1.length := hl1 ▸ hlt',
        '    have := hf1 k hlt',
        '    simpa [List.getElem?_append_left hlt, List.getElem?_append_left hlti] using this',
        '  · have hk2 : k - c1.length < c2.length := by simp at hk; omega',
        '    have hgei : i1.length ≤ k := by omega',
        '    have := hf2 (k - c1.length) hk2',
        '    have hgec : c1.length ≤ k := by omega',
        '    simpa [List.getElem?_append_right hgec, List.getElem?_append_right hgei, hl1] using this',
        '',
        '',
    ]

    eval_prop_simps = (
        'eval_boolAnd_true, eval_boolAnd_false, eval_boolOr_true, eval_boolOr_false, '
        'eval_boolNot_true, eval_boolNot_false, '
        'eval_implies_true, eval_intLe_true, eval_intLe_false, eval_intGe_true, eval_intGe_false, '
        'eval_equal_int_true, eval_equal_int_false, eval_notEqual_int_true, eval_notEqual_int_false, '
        'eval_equal_oct_true, eval_equal_oct_false, eval_notEqual_oct_true, eval_notEqual_oct_false, '
        'eval_equal_bool_true, eval_equal_bool_false'
    )

    # Pre-build common invariant unpacking tactic (4-step so no @decide wrapper survives)
    def _unpack_invs(ind: str) -> list[str]:
        ninv = len(model.get('invariants', []))
        out = [
            f'{ind}have hinv := hadm.valid',
            f'{ind}simp only [invariantsHold, Approved.model, {ir_simp}FormalSpecAgent.TypedMachine.eval, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at hinv',
            f'{ind}(try dsimp only [FormalSpecAgent.TypedIR.Value] at hinv)',
            f'{ind}simp only [{eval_prop_simps}] at hinv',
            f'{ind}simp only [FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedIR.Value, Int.ofNat_eq_natCast, List.length_eq_zero_iff] at hinv',
        ]
        # Flatten nested ∧ from invariantsHold
        if ninv == 1:
            out.append(f'{ind}have hinv_0 := hinv')
        elif ninv > 1:
            names = [f'hinv_{k}' for k in range(ninv)]
            out.append(f'{ind}rcases hinv with ⟨{", ".join(names)}⟩')
        return out

    theorems: list[str] = []

    def _add_thm(name: str) -> None:
        theorems.append(name)

    # Helper to compute `argsMatchesIR` -> concrete args list + `fsaNormExtEventArgs` eq
    def _unpack_args(ind: str, ei: int) -> list[str]:
        kinds = ev_kinds[ei]
        out = [f'{ind}have hargs_m : argsMatchesIR {ei} args fields := hargs']
        if not kinds:
            out.append(f'{ind}have hargs_eq : args = [] := List.eq_nil_of_length_eq_zero hargs_m')
            return out
        # Extract each element from `args[fi]? = some ...`
        parts = [f'ha_len' ] + [f'⟨ha{fi}, hbd{fi}⟩' for fi in range(len(kinds))]
        # Right-associated rcases for `A ∧ B ∧ C ...`
        if len(kinds) == 1:
            pat = '⟨ha_len, ha0, hbd0⟩'
        else:
            pat = '⟨ha_len, ' + ', '.join(f'ha{fi}, hbd{fi}' for fi in range(len(kinds))) + '⟩'
        out.append(f'{ind}dsimp only [argsMatchesIR] at hargs_m')
        out.append(f'{ind}rcases hargs_m with {pat}')
        # Prove `args = [a0, a1, ...]` by list length & index
        elems = []
        for fi, fk in enumerate(kinds):
            elems.append(f'.int (fields.integers {fi})' if fk == 0 else f'.bytes (fields.buffers {fi})')
        list_lit = '[' + ', '.join(elems) + ']'
        out.append(f'{ind}have hargs_eq : args = {list_lit} := by')
        out.append(f'{ind}  apply List.ext_getElem (by simp [ha_len])')
        out.append(f'{ind}  intro k hk1 hk2')
        out.append(f'{ind}  have hk_cases : ' + ' ∨ '.join(f'k = {fi}' for fi in range(len(kinds))) + ' := by omega')
        if len(kinds) == 1:
            out.append(f'{ind}  subst hk_cases; simp at ha0; exact ha0')
        else:
            out.append(f'{ind}  rcases hk_cases with ' + ' | '.join(f'rfl' for _ in range(len(kinds))))
            for fi in range(len(kinds)):
                out.append(f'{ind}  · have h := ha{fi}; simp [List.getElem?_eq_getElem hk1] at h; exact h')
        return out

    # Helper to compute `argsMatchesIR` facts for `bvars` & `svars`
    def _unpack_rel(ind: str) -> list[str]:
        out = [f'{ind}rcases hrel with ⟨hrel_st, hrel_now, hrel_ni64, hrel_tmr, hrel_sv, hrel_bv⟩']
        if num_svars == 1:
            out.append(f'{ind}rcases hrel_sv with ⟨hsv0, hsvi0⟩')
        elif num_svars > 1:
            out.append(f'{ind}rcases hrel_sv with ⟨' + ', '.join(f'⟨hsv{i}, hsvi{i}⟩' for i in range(num_svars)) + '⟩')
        if num_bvars == 1:
            out.append(f'{ind}rcases hrel_bv with ⟨hbv0, hbvc0⟩')
        elif num_bvars > 1:
            out.append(f'{ind}rcases hrel_bv with ⟨' + ', '.join(f'⟨hbv{i}, hbvc{i}⟩' for i in range(num_bvars)) + '⟩')
        return out

    # Common C simplification lemmas for `evalExtI`, `evalExtB`, `evalExtStmts`
    # NOTE: `evalExtInvs` is intentionally excluded and proved once per strict mode via `evalExtInvs_{tag}_of_ir`.
    c_eval_simps = (
        'evalExtI, evalExtB, evalExtBList, evalExtPackList, evalExtFields, evalExtStmts, '
        'evalExtGuard, evalExtRunAction, evalExtBucketAux, evalExtFire, '
        'setExtSVar, setExtBVar, setLocInt, setLocBytes, argsToEnv, emptyEnv, '
        'fsaSliceEq, fsaPack8, fsaPack16, fsaPack32, fsaByteExtract'
    )
    c_eval_simps_no_pack = (
        'evalExtI, evalExtB, evalExtBList, evalExtPackList, evalExtFields, evalExtStmts, '
        'evalExtGuard, evalExtRunAction, evalExtBucketAux, evalExtFire, '
        'setExtSVar, setExtBVar, setLocInt, setLocBytes, argsToEnv, emptyEnv, '
        'fsaSliceEq'
    )

    for mode in modes:
        tag = 'fast' if mode == 'system-fast' else 'strict'
        cfg_n = f'cfg_{tag}'
        mod_n = f'cModule_{tag}'
        pm = parsed_by_mode[mode]
        check_invs = _macro_int(pm['build_config']['macros'], f'{pfx_u}_CHECK_INVARIANTS', 0) != 0
        atomic_rb = _macro_int(pm['build_config']['macros'], f'{pfx_u}_ATOMIC_ROLLBACK', 0) != 0
        check_conf = _macro_int(pm['build_config']['macros'], f'{pfx_u}_CHECK_CONFLICTS', 0) != 0

        # 1. init_refines_{tag}
        t_init = f'init_refines_{tag}'
        lines.extend([
            f'theorem {t_init} : ExtStateRelM zeroCExtMachine Approved.initial := by',
            '  unfold ExtStateRelM zeroCExtMachine Approved.initial',
            '  refine ⟨rfl, rfl, by decide, rfl, ?_, ?_⟩',
            '  · simp [inI64, Int64Min, Int64Max]',
            '  · simp',
            '',
        ])
        _add_thm(t_init)

        # 2. next_due_ms_refines_{tag}
        t_ndue = f'next_due_ms_refines_{tag}'
        lines.extend([
            f'theorem {t_ndue} (c : CExtMachine) (s : Snapshot) (hrel : ExtStateRelM c s) :',
            '    nextTimer s = none := by',
            '  simp [nextTimer, hrel.2.2.2.1]',
            '',
        ])
        _add_thm(t_ndue)

        # 3. tick_one_ws_refines_{tag}
        t_tick = f'tick_one_ws_refines_{tag}'
        lines.extend([
            f'theorem {t_tick} (c : CExtMachine) (s : Snapshot) (upToMs : Int)',
            '    (hrel : ExtStateRelM c s) (hni64 : inI64 upToMs) :',
            f'    if upToMs < s.now then evalExtTickOneWs {cfg_n} {mod_n} c upToMs = some (-FSA_ERR_NONMONOTONIC, c, -1)',
            f'    else ∃ c\', evalExtTickOneWs {cfg_n} {mod_n} c upToMs = some (0, c\', -1) ∧ ExtStateRelM c\' {{ s with now := upToMs }} := by',
            '  split',
            f'  · unfold evalExtTickOneWs; rw [hrel.2.1]; simp [‹upToMs < s.now›]',
            f'  · refine ⟨{{ c with nowMs := upToMs }}, ?_, ?_⟩',
            f'    · unfold evalExtTickOneWs; rw [hrel.2.1]; simp [‹¬ upToMs < s.now›]',
            '    · exact ⟨hrel.1, rfl, hni64, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩',
            '',
        ])
        _add_thm(t_tick)

        # 4. step_ws_api_reject_{tag}
        t_api = f'step_ws_api_reject_{tag}'
        lines.extend([
            f'theorem {t_api} (c : CExtMachine) (nowMs ev : Int) (args : List CExtVal)',
            f'    (hbad : fsaNormExtEventArgs {mod_n} ev args ≠ FSA_OK) :',
            f'    evalExtStepWs {cfg_n} {mod_n} c nowMs ev args = some (-(fsaNormExtEventArgs {mod_n} ev args), c, [], -1) := by',
            '  unfold evalExtStepWs',
            '  have h : (fsaNormExtEventArgs ' + mod_n + ' ev args != FSA_OK) = true := by',
            '    simp [bne_iff_ne, hbad]',
            '  simp [h]',
            '',
        ])
        _add_thm(t_api)

        # 5. step_ws_nonmono_{tag}
        t_nm = f'step_ws_nonmono_{tag}'
        lines.extend([
            f'theorem {t_nm} (c : CExtMachine) (nowMs ev : Int) (args : List CExtVal)',
            f'    (hok : fsaNormExtEventArgs {mod_n} ev args = FSA_OK)',
            '    (hlt : nowMs < c.nowMs) :',
            f'    evalExtStepWs {cfg_n} {mod_n} c nowMs ev args = some (-FSA_ERR_NONMONOTONIC, c, [], -1) := by',
            '  unfold evalExtStepWs',
            '  simp [hok, hlt, FSA_OK]',
            '',
        ])
        _add_thm(t_nm)

        # 6. commit_before_emit_{tag} (instantiating generic TVExtCore theorem!)
        t_cbe = f'commit_before_emit_{tag}'
        lines.extend([
            f'theorem {t_cbe} (m m\' : CExtMachine) (env : CExtEnv) (err err\' : Int) (aidx nextSt : Nat) (emits : List CEmit)',
            f'    (hrun : evalExtRunAction {cfg_n} {mod_n} m env err aidx nextSt = some (false, m\', emits, err\')) :',
            '    emits = [] :=',
            f'  commit_before_emit_empty_on_err {cfg_n} {mod_n} m m\' env err err\' aidx nextSt emits rfl hrun',
            '',
        ])
        _add_thm(t_cbe)

        if check_invs:
            ninv = len(model.get('invariants', []))
            sv_r_pat = ', '.join(f'⟨hsv{i}, hsvi{i}⟩' for i in range(num_svars))
            bv_r_pat = ', '.join(f'⟨hbv{i}, hbvc{i}⟩' for i in range(num_bvars))
            inv_rcases = (
                f'  rcases hrel\' with ⟨_, _, _, _, hrel_sv, hrel_bv⟩',
                *(
                    [f'  rcases hrel_sv with ⟨{sv_r_pat}⟩'] if num_svars > 1
                    else ([f'  rcases hrel_sv with {sv_r_pat}'] if num_svars == 1 else [])
                ),
                *(
                    [f'  rcases hrel_bv with ⟨{bv_r_pat}⟩'] if num_bvars > 1
                    else ([f'  rcases hrel_bv with {bv_r_pat}'] if num_bvars == 1 else [])
                ),
            )
            sv_rw_i = ''.join(f', hsv{i}' for i in range(num_svars))
            bv_rw_i = ''.join(f', hbv{i}' for i in range(num_bvars))
            lines.extend([
                f'private theorem evalExtInvs_{tag}_of_ir (m : CExtMachine) (s\' : Snapshot)',
                f'    (hinv\' : invariantsHold Approved.model s\' = true) (hrel\' : ExtStateRelM m s\') :',
                f'    evalExtInvs {cfg_n} {mod_n}.byteCap m emptyEnv FSA_OK {mod_n}.invariants = some (true, FSA_OK) := by',
                *inv_rcases,
                f'  have hinv := hinv\'',
                f'  simp only [invariantsHold, Approved.model, {ir_simp}FormalSpecAgent.TypedMachine.eval, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at hinv',
                f'  (try dsimp only [FormalSpecAgent.TypedIR.Value] at hinv)',
                f'  simp only [{eval_prop_simps}] at hinv',
                f'  simp only [FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedIR.Value, Int.ofNat_eq_natCast, List.length_eq_zero_iff] at hinv',
                f'  unfold evalExtInvs {mod_n}',
                f'  simp only [evalExtInvs, {c_eval_simps}, FSA_OK, bind, Option.bind_some, Option.bind_none, bind_ite_option, ite_ne_zero_one_zero, ite_eq_zero_one_zero, ite_bne_zero_one_zero, ite_beq_zero_one_zero, inI64, Int64Min, Int64Max, Bool.false_eq_true, Bool.true_eq_false, bne_self_eq_false, beq_self_eq_true, bne_iff_ne, beq_iff_eq, Int.ofNat_eq_natCast, ↓reduceIte{sv_rw_i}{bv_rw_i}]',
                f'  repeat\' (first | rfl | split)',
                f'  all_goals (first | rfl | (simp only [Option.some.injEq, Prod.mk.injEq, and_true]; try omega) | omega)',
                '',
            ])

        # 7. Decomposed per-rule lemmas `rule_{ri}_refines_{tag}`
        rule_gidx = tb['rule_gidx']
        rule_aidx = tb['rule_aidx']
        rule_to_state = tb['rule_to_state']
        bkt_rules = tb['bkt_rules']
        bkt_off = tb['bkt_off']
        bkt_len = tb['bkt_len']
        se_bkt = tb['se_bkt']

        for ri, rdef in enumerate(rules):
            si = state_names.index(rdef['from'])
            ei = event_names.index(rdef['event'])
            to_st = rule_to_state[ri]
            gi = rule_gidx[ri]
            ai = rule_aidx[ri]
            bid = se_bkt[si][ei]
            assert bid >= 0
            rlist = bkt_rules[bkt_off[bid]:bkt_off[bid] + bkt_len[bid]]
            assert rlist == [ri], f'Expected single-rule bucket for rule {ri}, got {rlist}'
            has_cap_risk = _action_has_byte_cap_risk(
                pm['parsed_bodies']['run_action']['actions'][ai],
                pm['parsed_bodies'],
            )

            t_rule = f'rule_{ri}_refines_{tag}'
            lines.extend([
                f'theorem {t_rule} (c : CExtMachine) (s : Snapshot) (nowMs : Int) (args : List CExtVal) (fields : TypedIR.Values)',
                '    (hrel : ExtStateRelM c s)',
                '    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
                '    (hni64 : inI64 nowMs)',
                '    (hle : s.now ≤ nowMs)',
                f'    (hst : s.state = {si})',
                f'    (hargs : argsMatchesIR {ei} args fields)',
                f'    (hg : FormalSpecAgent.TypedMachine.eval {{ s with now := nowMs }} fields Approved.rule_{ri}.guard = true) :',
            ])
            if has_cap_risk:
                lines.extend([
                    f'    (∃ c\' emits b,',
                    f'      evalExtStepWs {cfg_n} {mod_n} c nowMs {ei} args = some (FSA_OK, c\', emits, {ri}) ∧',
                    f'      dispatch Approved.model s {ei} fields nowMs = .ok b ∧',
                    f'      ExtStateRelM c\' b.after ∧',
                    f'      emitsMatchIR emits (b.trace.flatMap Transition.emitted)) ∨',
                    f'    (∃ c\',',
                    f'      evalExtStepWs {cfg_n} {mod_n} c nowMs {ei} args = some (-FSA_ERR_BYTE_CAP, c\', [], {ri}) ∧',
                    f'      {"c\' = c" if atomic_rb else "True"}) := by',
                ])
            else:
                lines.extend([
                    f'    ∃ c\' emits b,',
                    f'      evalExtStepWs {cfg_n} {mod_n} c nowMs {ei} args = some (FSA_OK, c\', emits, {ri}) ∧',
                    f'      dispatch Approved.model s {ei} fields nowMs = .ok b ∧',
                    f'      ExtStateRelM c\' b.after ∧',
                    f'      emitsMatchIR emits (b.trace.flatMap Transition.emitted) := by',
                ])

            lines.extend(_unpack_rel('  '))
            lines.extend(_unpack_invs('  '))
            lines.extend(_unpack_args('  ', ei))
            ninv = len(model.get('invariants', []))
            lines.extend([
                f'  have hgs := hg',
                f'  simp only [Approved.rule_{ri}, {ir_simp}FormalSpecAgent.TypedMachine.eval] at hgs',
                f'  (try dsimp only [FormalSpecAgent.TypedIR.Value] at hgs)',
                f'  (try simp only [{eval_prop_simps}] at hgs)',
                f'  (try simp only [FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedIR.Value, Int.ofNat_eq_natCast, List.length_eq_zero_iff] at hgs)',
                f'  have hnorm : fsaNormExtEventArgs {mod_n} {ei} args = FSA_OK := by',
                f'    rw [hargs_eq]; unfold fsaNormExtEventArgs {mod_n}; simp [fsaNormExtEventArgs.chk, FSA_OK, FSA_ERR_BYTE_CAP{"".join(f", hbd{fi}" for fi in range(len(ev_kinds[ei])))}]; try omega',
                # Advance on IR (no timers)
                f'  have hnext : nextTimer {{ s with now := nowMs }} = none := by simp [nextTimer, hrel_tmr]',
                f'  have hadv : advance Approved.model s nowMs = .ok {{ after := {{ s with now := nowMs }}, trace := [] }} := advance_no_timers s nowMs hrel_tmr hle',
                # Enabled rules = [rule_ri]
                f'  have h_en : enabled Approved.model {{ s with now := nowMs }} {ei} fields = [Approved.rule_{ri}] := by',
                f'    unfold enabled',
                f'    simp only [Approved.model, List.filter_cons, List.filter_nil, ' + ', '.join(f'Approved.rule_{k}' for k in range(len(rules))) + f', hst, beq_iff_eq, Bool.true_and, Bool.false_and, Nat.reduceEqDiff, decide_true, decide_false, ↓reduceIte]',
                f'    have hgf := hg; rw [hst] at hgf; unfold Approved.rule_{ri} at hgf; simp [hgf]',
                f'  have hdisp : dispatch Approved.model s {ei} fields nowMs = match fire Approved.model {{ s with now := nowMs }} {ei} fields none with | .error f => .error f | .ok t => .ok {{ after := t.after, trace := [t] }} := by',
                f'    unfold dispatch',
                f'    have hev_mem : {ei} ∈ Approved.model.externalEvents := by simp [Approved.model]',
                f'    simp only [hev_mem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadv, external, hrel_tmr, nextTimer, show ¬ nowMs < nowMs by omega]',
                f'    rfl',
                f'  have hfire : fire Approved.model {{ s with now := nowMs }} {ei} fields none =',
                f'      match work Approved.rule_{ri}.actions (withoutFiring {{ s with now := nowMs }} none) fields [] with',
                f'      | .error f => .error f',
                f'      | .ok (snap, em) => .ok {{ after := {{ snap with state := Approved.rule_{ri}.target }}, rule := Approved.rule_{ri}.id, event := {ei}, fields := fields, emitted := em }} := by',
                f'    rw [fire, h_en]; dsimp only; unfold runRule withoutFiring',
                f'    simp only [Approved.rule_{ri}, {ir_simp}work, FormalSpecAgent.TypedMachine.eval, invariantsHold, Approved.model, setValue, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.true_and, Bool.and_true]',
                f'    (try dsimp only [FormalSpecAgent.TypedIR.Value])',
                f'    simp only [{eval_prop_simps}]',
                f'    simp only [FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedIR.Value, equalValue_int_eq, equalValue_oct_eq, byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast, Nat.reduceEqDiff, ↓reduceIte]',
                f'    first',
                f'      | rfl',
                f'      | (refine Eq.trans (ite_true_of ?_) rfl; (try simp only [Int.ofNat_eq_natCast, List.length_take, List.length_drop]); (try simp only [{", ".join(f"← hbv{i}" for i in range(num_bvars)) + (", " if num_bvars and num_svars else "") + ", ".join(f"← hsv{i}" for i in range(num_svars))}]); (repeat\' (first | constructor | omega)))',
                f'      | (split <;> first | rfl | (exfalso; (try simp only [Int.ofNat_eq_natCast, List.length_take, List.length_drop] at *); (try simp only [{", ".join(f"← hbv{i}" for i in range(num_bvars)) + (", " if num_bvars and num_svars else "") + ", ".join(f"← hsv{i}" for i in range(num_svars))}] at *); omega))',
            ])
            # Rewrite byte-slice/pack/concat/csum lemmas cleanly!
            # Evaluate C step and match IR!
            lines.extend([
                f'  have hge_ev : ({ei} : Int) ≥ 0 := by decide',
                f'  have hnotlt : ¬ nowMs < c.nowMs := by omega',
                f'  have hg_c : evalExtGuard {cfg_n} {mod_n} {{ c with nowMs := nowMs }} (argsToEnv args) FSA_OK {gi} = some (true, FSA_OK) := by',
                f'    rw [hargs_eq]',
                f'    simp only [evalExtGuard, {mod_n}, {c_eval_simps}, FSA_OK, List.getElem?_cons_zero, List.getElem?_cons_succ, bind, Option.bind_some, Option.bind_none, bind_ite_option, ite_ne_zero_one_zero, ite_eq_zero_one_zero, ite_bne_zero_one_zero, ite_beq_zero_one_zero, Bool.false_eq_true, Bool.true_eq_false, bne_self_eq_false, beq_self_eq_true, bne_iff_ne, beq_iff_eq, Int.ofNat_eq_natCast, ↓reduceIte' + ''.join(f', hsv{i}' for i in range(num_svars)) + ''.join(f', hbv{i}' for i in range(num_bvars)) + ']',
                f'    repeat\' (first | rfl | split)',
                f'    all_goals (first | rfl | (simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq, and_true]; omega) | omega)',
            ])
            # Collect generic rule emit schemas from model['transitions'][ri]['actions']
            emit_field_counts: list[int] = []
            for act in rdef.get('actions', []):
                if isinstance(act, dict) and 'emit' in act:
                    em = act['emit']
                    ev_spec = model.get('messages', {}).get(em.get('message'), {})
                    emit_field_counts.append(len(ev_spec.get('fields', em.get('fields', {}))))
            # Build generic slice_ok / assign_ok rewrite args
            bv_cap_hyps = [f'  have hbv{bi}_cap : (s.values.buffers {bvar_ir_slots[bi]}).length ≤ {byte_cap} := by omega' for bi in range(num_bvars)]
            ev_b_ok = [f'fsaSliceSub_ok_zero {byte_cap} _ _ _ hbd{fi}' for fi, fk in enumerate(ev_kinds[ei]) if fk == 3]
            bv_ok = [f'fsaSliceSub_ok_zero {byte_cap} _ _ _ hbv{bi}_cap' for bi in range(num_bvars)]
            assign_ok = [
                f'fsaAssignBvar_ok_zero {cap} _ _ (byteSlice_len_le_{cap} _ 0), fsaAssignBvar_ok_zero {cap} _ ([] : Bytes) (by simp)'
                for cap in sorted(set(bvar_caps))
            ]
            slice_assign_rws = ', '.join([*ev_b_ok, *bv_ok, *assign_ok])
            sv_rw = ''.join(f', hsv{i}' for i in range(num_svars))
            bv_rw = ''.join(f', hbv{i}' for i in range(num_bvars))
            sv_rel_rw = ''.join(f', hsv{i}, hsvi{i}' for i in range(num_svars))
            bv_rel_rw = ''.join(f', hbv{i}, hbvc{i}' for i in range(num_bvars))
            # Common `emitsMatchIR` closer parameterized by emit_field_counts
            def _emit_closer(ind_e: str, include_pack: bool = False) -> list[str]:
                if not emit_field_counts:
                    return [f'{ind_e}unfold emitsMatchIR; simp']
                out_e = [
                    f'{ind_e}unfold emitsMatchIR emitMatchesIR fieldMatchesIR',
                    f'{ind_e}simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd, true_and]',
                    f'{ind_e}intro i hi',
                ]
                if len(emit_field_counts) == 1:
                    out_e.append(f'{ind_e}have hi0 : i = 0 := by omega')
                    out_e.append(f'{ind_e}subst hi0')
                else:
                    disj = ' ∨ '.join(f'i = {k}' for k in range(len(emit_field_counts)))
                    out_e.append(f'{ind_e}have hi_cases : {disj} := by omega')
                    out_e.append(f'{ind_e}rcases hi_cases with ' + ' | '.join('rfl' for _ in emit_field_counts))
                for k, nfc in enumerate(emit_field_counts):
                    p = ind_e + ('  ' if len(emit_field_counts) > 1 else '')
                    if len(emit_field_counts) > 1:
                        out_e.append(f'{ind_e}· simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, true_and]')
                    else:
                        out_e.append(f'{ind_e}simp only [List.getElem?_cons_zero, List.length_cons, List.length_nil, Nat.reduceAdd, true_and]')
                    out_e.append(f'{p}intro j hj')
                    j_disj = ' ∨ '.join(f'j = {j}' for j in range(nfc))
                    out_e.append(f'{p}have hj_cases : {j_disj} := by omega')
                    out_e.append(f'{p}rcases hj_cases with ' + ' | '.join('rfl' for _ in range(nfc)))
                    pack_parts: list[str] = [
                        'List.flatten', 'List.append_nil', 'List.nil_append',
                        'List.cons_append', 'List.append_assoc',
                        'fsaPack16_csum_ite',
                    ]
                    pack_parts.extend(f'fsaByteExtract_eq_byteMod _ _ hnn_sv{i}' for i in range(num_svars))
                    pack_parts.extend(f'fsaByteExtract_eq_byteMod _ _ hnn_ev{fi}' for fi, fk in enumerate(ev_kinds[ei]) if fk == 0)
                    pack_parts.extend(['ValueOps.pack16', 'ValueOps.pack8'])
                    pack_extra = (', ' + ', '.join(pack_parts)) if include_pack else ''
                    for j in range(nfc):
                        if include_pack:
                            out_e.append(f'{p}· simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, {ir_simp}FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, equalValue_int_eq, equalValue_int_ne, equalValue_oct_eq, equalValue_oct_ne, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedIR.Value, Bool.not_eq_true\', Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, List.replicate, Int.ofNat_eq_natCast, byteSlice, ite_ne_zero_one_zero, ite_eq_zero_one_zero, ite_bne_zero_one_zero, ite_beq_zero_one_zero, ↓reduceIte{pack_extra}]')
                            len_rws = ', '.join(f'fsaByteExtract_eq_byteMod _ _ hnn_len_{fi}' for fi, fk in enumerate(ev_kinds[ei]) if fk == 3)
                            if len_rws:
                                out_e.append(f'{p}  all_goals (try simp only [{len_rws}, ValueOps.pack16, ValueOps.pack8])')
                            out_e.append(f'{p}  all_goals (try simp only [ite_not_and_zero, ite_not_ite_zero, decide_eq_false_and_eq_false, ite_int_ne_zero_iff, ite_int_eq_zero_iff, eq_zero_of_not_ite, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, List.flatten_cons, List.flatten_nil, list_append_eq, List.append_nil, List.nil_append, List.cons_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil, pack16_len, pack8_len, pack32_len, nat_add_const_pull3, nat_add_const_pull4, nat_add_const_pull, nat_add_const_pull2, Nat.reduceAdd, Int.natCast_add, fsaPack16_csum_ite, ValueOps.pack16, ValueOps.pack8, fsaByteExtract, Int.toNat_natCast, Int.toNat_zero, int_toNat_lit, Nat.pow_zero, Nat.div_one, Nat.reduceMod, Int.ofNat_eq_natCast, pow8_int, pow0_int, pow8_natcast, pow0_natcast, Int.ediv_one, int_ediv_natcast_one])')
                            out_e.append(f'{p}  all_goals (try rfl)')
                        else:
                            out_e.append(f'{p}· simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, {ir_simp}FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedIR.Value, equalValue, Bool.not_eq_true\', Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, List.replicate, Int.ofNat_eq_natCast, byteSlice]')
                            out_e.append(f'{p}  all_goals (try rfl)')
                return out_e

            # Common unified hstep_unfold (inlines `{ c with nowMs := nowMs }`, no `let c1`)
            hstep_lines = [
                f'  have hstep_unfold : evalExtStepWs {cfg_n} {mod_n} c nowMs {ei} args =',
                f'      match evalExtRunAction {cfg_n} {mod_n} {{ c with nowMs := nowMs }} (argsToEnv args) FSA_OK {ai} {to_st} with',
                f'      | none => none',
                f'      | some (okA, c2, em, e2) =>',
                f'          if okA then some (FSA_OK, c2, em, {ri})',
                f'          else some (if e2 != FSA_OK then -e2 else -FSA_ERR_INVALID_ARG, {"c" if atomic_rb else "c2"}, em, {ri}) := by',
                f'    have hfire_c : evalExtFire {cfg_n} {mod_n} {{ c with nowMs := nowMs }} (argsToEnv args) {ei} FSA_OK =',
                f'        match evalExtRunAction {cfg_n} {mod_n} {{ c with nowMs := nowMs }} (argsToEnv args) FSA_OK {ai} {to_st} with',
                f'        | none => none',
                f'        | some (okA, m\', em, e2) => some (okA, m\', em, {ri}, e2) := by',
                f'      unfold evalExtFire',
                f'      have hst_lt : c.state < {mod_n}.numStates := by rw [hrel_st, hst]; decide',
                f'      have hev_lt : ({ei} : Int) < Int.ofNat {mod_n}.numEvents := by decide',
                f'      simp only [hst_lt, hge_ev, hev_lt, and_self, ↓reduceIte]',
                f'      have hbid : (({mod_n}.seBkt.getD c.state []).getD ({ei} : Int).toNat (-1)) = {bid} := by rw [hrel_st, hst]; decide',
                f'      rw [hbid]',
                f'      have hbid_ge : ({bid} : Int) ≥ 0 := by decide',
                f'      simp only [hbid_ge, ↓reduceIte]',
                f'      have hrlist : ({mod_n}.bktRules.drop ({mod_n}.bktOff.getD ({bid} : Int).toNat 0)).take ({mod_n}.bktLen.getD ({bid} : Int).toNat 0) = [{ri}] := by decide',
                f'      rw [hrlist]',
                f'      have hrg : {mod_n}.ruleGidx.getD {ri} 0 = {gi} := by decide',
                f'      have hra : {mod_n}.ruleAidx.getD {ri} 0 = {ai} := by decide',
                f'      have hrt : {mod_n}.ruleToState.getD {ri} 0 = {to_st} := by decide',
                f'      simp only [evalExtBucketAux, hrg, hg_c, bind, Option.bind_some]',
                f'      have hcc : {cfg_n}.checkConflicts = {"true" if check_conf else "false"} := rfl',
                f'      simp only [hcc, ↓reduceIte, evalExtBucketAux, bind, Option.bind_some, Option.bind_none, Option.bind, bne_self_eq_false, Bool.false_eq_true, show ((0 : Int) + 1 != 1) = false by decide, show (Int.ofNat {ri} < 0) = False by decide, show ((Nat.cast {ri} : Int) < 0) = False by decide, show (Int.ofNat {ri}).toNat = {ri} from rfl, hra, hrt]',
                f'      cases evalExtRunAction {cfg_n} {mod_n} {{ c with nowMs := nowMs }} (argsToEnv args) FSA_OK {ai} {to_st} with',
                f'      | none => rfl',
                f'      | some x => rcases x with ⟨okA, m\', em, e2⟩; rfl',
                f'    unfold evalExtStepWs',
                f'    rw [hnorm]',
                f'    simp only [hnotlt, hge_ev, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some, hfire_c]',
                f'    have hrb : {cfg_n}.atomicRollback = {"true" if atomic_rb else "false"} := rfl',
                f'    cases evalExtRunAction {cfg_n} {mod_n} {{ c with nowMs := nowMs }} (argsToEnv args) FSA_OK {ai} {to_st} with',
                f'    | none => rfl',
                f'    | some x => rcases x with ⟨okA, c2, em, e2⟩; cases okA <;> simp [FSA_OK, hrb, Option.bind]',
            ]

            lines.extend(bv_cap_hyps)
            lines.extend([
                f'  have hir_eval := hdisp',
                f'  rw [hfire] at hir_eval',
                f'  simp only [Approved.rule_{ri}, work, withoutFiring, setValue] at hir_eval',
            ])
            lines.extend(hstep_lines)

            cap_ops = _action_cap_risk_ops(
                pm['parsed_bodies']['run_action']['actions'][ai],
                pm['parsed_bodies'],
            )
            if has_cap_risk:
                # Generic ONE-SPLIT proof for actions with byte_cap-checked primitives (rtLenCap / rtCsumv / rtConcatv)
                has_lc = 'rt_len_cap' in cap_ops
                has_cs = 'rt_csum' in cap_ops
                has_cat = 'rt_concat' in cap_ops
                err_chain = '(Or.inl rfl)'
                if has_lc:
                    err_chain = '(fsaLenCap_err_cases _ _)'
                if has_cs:
                    err_chain = f'(fsaChecksum16v_err_cases _ _ _ {err_chain})'
                if has_cat:
                    err_chain = f'(fsaConcatv_err_cases _ _ _ {err_chain})'
                unwind_lines: list[str] = [f'  · have h3z := Classical.byContradiction hfinal_ok']
                cur_h = 'h3z'
                if has_cat:
                    next_h = 'h2z' if (has_cs or has_lc) else '_'
                    unwind_lines.append(f'    have ⟨{next_h}, hcat_val⟩ := fsaConcatv_eq_of_snd_zero _ _ _ {cur_h}')
                    cur_h = next_h
                if has_cs:
                    next_h = 'h1z' if has_lc else '_'
                    unwind_lines.append(f'    have ⟨{next_h}, hcs_val⟩ := fsaChecksum16v_eq_of_snd_zero _ _ _ {cur_h}')
                    cur_h = next_h
                if has_lc:
                    unwind_lines.append(f'    have ⟨_, hlc_val⟩ := fsaLenCap_eq_of_snd_zero _ _ _ {cur_h}')
                unwind_lines.append(f'    rw [h3z] at hact_eq')
                if has_cat:
                    unwind_lines.append(f'    rw [hcat_val] at hact_eq')
                if has_cs:
                    unwind_lines.append(f'    rw [hcs_val] at hact_eq')
                if has_lc:
                    unwind_lines.append(f'    (try rw [hlc_val] at hact_eq)')
                nn_hyps = (
                    [f'  have hnn_sv{i} : 0 ≤ s.values.integers {svar_ir_slots[i]} := by omega' for i in range(num_svars)]
                    + [f'  have hnn_ev{fi} : 0 ≤ fields.integers {fi} := by omega' for fi, fk in enumerate(ev_kinds[ei]) if fk == 0]
                )
                nn_names = (
                    [f'hnn_sv{i}' for i in range(num_svars)]
                    + [f'hnn_ev{fi}' for fi, fk in enumerate(ev_kinds[ei]) if fk == 0]
                )
                add_hyps = [
                    f'  have hadd_ok_{fi} : inI64 8 ∧ inI64 ↑(fields.buffers {fi}).length ∧ inI64 (8 + ↑(fields.buffers {fi}).length) := by simp only [inI64, Int64Min, Int64Max]; omega'
                    for fi, fk in enumerate(ev_kinds[ei]) if fk == 3 and has_lc
                ]
                add_names = [f'hadd_ok_{fi}' for fi, fk in enumerate(ev_kinds[ei]) if fk == 3 and has_lc]
                nn_len_hyps = [
                    f'  have hnn_len_{fi} : 0 ≤ (8 + ↑(fields.buffers {fi}).length : Int) := by omega'
                    for fi, fk in enumerate(ev_kinds[ei]) if fk == 3 and has_lc
                ]
                nn_len_names = [f'hnn_len_{fi}' for fi, fk in enumerate(ev_kinds[ei]) if fk == 3 and has_lc]
                nn_lc_rws = ', '.join(f'fsaLenCap_nonneg _ _ _ hnn_len_{fi}' for fi, fk in enumerate(ev_kinds[ei]) if fk == 3 and has_lc)
                nn_lc_part = f', {nn_lc_rws}' if nn_lc_rws else ''
                extra_simp_names = ', '.join([*add_names, *nn_names, *nn_len_names])
                extra_simp_part = f'{extra_simp_names}, ' if extra_simp_names else ''
                lines.extend([
                    *nn_hyps,
                    *add_hyps,
                    *nn_len_hyps,
                    f'  generalize hact_def : evalExtRunAction {cfg_n} {mod_n} {{ c with nowMs := nowMs }} (argsToEnv args) FSA_OK {ai} {to_st} = actRes',
                    f'  have hact_eq := hact_def.symm',
                    f'  rw [hargs_eq] at hact_eq',
                    f'  simp only [evalExtRunAction, {cfg_n}, {mod_n}, {c_eval_simps_no_pack}, FSA_OK, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceEqDiff, bind, Option.bind_some, Option.bind_none, ite_some_eq, ite_pair_eq, ite_self, ite_ne_zero_one_zero, ite_eq_zero_one_zero, ite_bne_zero_one_zero, ite_beq_zero_one_zero, Bool.false_eq_true, Bool.true_eq_false, bne_self_eq_false, beq_self_eq_true, bne_iff_ne, beq_iff_eq, Int.ofNat_eq_natCast, ↓reduceIte{sv_rw}{bv_rw}{", " + slice_assign_rws if slice_assign_rws else ""}] at hact_eq',
                    f'  simp only [{extra_simp_part}and_self, Int.reduceLE, Int.reduceNeg, ne_eq, not_true_eq_false{nn_lc_part}, fsaChecksum16v_nonneg, ite_nonneg (show (0 : Int) ≤ 65535 by decide) (fsaChecksum16v_nonneg _ _ _), ↓reduceIte, bind, Option.bind_some, Option.bind_none] at hact_eq',
                    f'  rcases {"eq_ite_cases" if check_invs else "eq_some_tuple_ite_cases"} hact_eq with ⟨hfinal_err, hact_eq⟩ | ⟨hfinal_ok, hact_eq⟩',
                    f'  · (try dsimp only at hfinal_err)',
                    f'    have hfinal_cap := eq_cap_of_ne_zero {err_chain} hfinal_err',
                    f'    simp only [hfinal_err, hfinal_cap, ↓reduceIte] at hact_eq',
                    f'    right',
                    f'    rw [hstep_unfold, hact_def, hact_eq]',
                    f'    exact ⟨{"c" if atomic_rb else "{ c with nowMs := nowMs }"}, by simp [FSA_OK, FSA_ERR_BYTE_CAP], {"rfl" if atomic_rb else "trivial"}⟩',
                    *unwind_lines,
                    f'    simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hact_eq',
                    f'    have hrel_post : ExtStateRelM {{ c with state := {to_st}, nowMs := nowMs }} {{ s with state := {to_st}, now := nowMs }} := by',
                    f'      unfold ExtStateRelM',
                    f'      simp only [hrel_st, hrel_ni64, hrel_tmr, hst, hni64{sv_rel_rw}{bv_rel_rw}]',
                    f'      simp only [inI64, Int64Min, Int64Max] at *',
                    f'      repeat\' (first | omega | rfl | decide | assumption | apply And.intro)',
                    *(
                        [
                            f'    have hfire_ok := hfire',
                            f'    simp only [Approved.rule_{ri}, work, withoutFiring, setValue] at hfire_ok',
                            f'    have hinv_post := invariantsHold_of_fire_ok {{ s with now := nowMs }} {ei} fields _ hfire_ok',
                            f'    dsimp only at hinv_post',
                            f'    have hev_inv := evalExtInvs_{tag}_of_ir {{ c with state := {to_st}, nowMs := nowMs }} {{ s with state := {to_st}, now := nowMs }} hinv_post hrel_post',
                            f'    simp only [FSA_OK, {cfg_n}, {mod_n}, emptyEnv] at hev_inv',
                            f'    simp only [hev_inv, bind, Option.bind_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hact_eq',
                        ] if check_invs else []
                    ),
                    f'    left',
                    f'    rw [hstep_unfold, hact_def, hact_eq]',
                    f'    simp only [FSA_OK, not_true_eq_false, ↓reduceIte]',
                    f'    refine ⟨_, _, _, rfl, hir_eval, hrel_post, ?_⟩',
                    '    ' + '\n'.join(('' if idx == 0 else '    ') + l for idx, l in enumerate(_emit_closer('', include_pack=True))),
                ])
            else:
                hbd_rws = ''.join(f', hbd{fi}' for fi in range(len(ev_kinds[ei])))
                hrel_tac_lines = [
                    f'         unfold ExtStateRelM',
                    f'         simp [hrel_st, hrel_ni64, hrel_tmr, hni64{hbd_rws}{", " + ir_simp[:-2] if ir_simp else ""}{sv_rel_rw}{bv_rel_rw}, work, withoutFiring, setValue, byteSlice, List.length_take, List.length_drop, equalValue_int_eq, equalValue_int_ne, equalValue_oct_eq, equalValue_oct_ne, FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedIR.Value]',
                    f'         (try repeat\' split)',
                    f'         all_goals (try simp only [inI64, Int64Min, Int64Max] at *)',
                    f'         all_goals repeat\' (first | omega | rfl | decide | assumption | apply And.intro)',
                ]
                strict_inv_pre = (
                    [
                        f'  have hfire_ok := hfire',
                        f'  simp only [Approved.rule_{ri}, work, withoutFiring, setValue] at hfire_ok',
                        f'  have hinv_post := invariantsHold_of_fire_ok {{ s with now := nowMs }} {ei} fields _ hfire_ok',
                        f'  have hev_inv_eq := evalExtInvs_{tag}_of_ir',
                        f'  simp only [FSA_OK, {cfg_n}, {mod_n}, emptyEnv] at hev_inv_eq',
                        f'  rw [hev_inv_eq _ _ hinv_post (by',
                        *hrel_tac_lines,
                        f'         )]',
                        f'  simp only [bind, Option.bind_some, FSA_OK, Bool.not_true, Bool.false_eq_true, ↓reduceIte]',
                    ] if check_invs else []
                )
                strict_inv_step = []
                lines.extend([
                    f'  rw [hstep_unfold, hargs_eq]',
                    f'  simp only [evalExtRunAction, {c_eval_simps}, {cfg_n}, {mod_n}, FSA_OK, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceEqDiff, bind, Option.bind_some, Option.bind_none, ite_some_eq, ite_pair_eq, ite_self, ite_ne_zero_one_zero, ite_eq_zero_one_zero, ite_bne_zero_one_zero, ite_beq_zero_one_zero, Bool.false_eq_true, Bool.true_eq_false, bne_self_eq_false, beq_self_eq_true, bne_iff_ne, beq_iff_eq, Int.ofNat_eq_natCast, ↓reduceIte{sv_rw}{bv_rw}{", " + slice_assign_rws if slice_assign_rws else ""}]',
                    f'  (try simp only [inI64, Int64Min, Int64Max, List.length_take, List.length_drop, ne_eq, not_true_eq_false, ↓reduceIte, bind, Option.bind_some, Option.bind_none])',
                    f'  (try dsimp only)',
                    *strict_inv_pre,
                    f'  repeat\' split',
                    f'  all_goals (try dsimp only)',
                    f'  all_goals (try simp only [FSA_OK, bne_self_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false, ↓reduceIte])',
                    *strict_inv_step,
                    f'  all_goals first',
                    f'    | refine ⟨_, _, _, rfl, hir_eval,',
                    f'        by',
                    *hrel_tac_lines,
                    f'        ,',
                    f'        by',
                    *['         ' + l for l in _emit_closer('', include_pack=False)],
                    f'      ⟩',
                    f'    | (exfalso; (try simp only [inI64, Int64Min, Int64Max, Int.ofNat_eq_natCast, List.length_take, List.length_drop, byteSlice] at *); omega)',
                ])
            lines.append('')
            _add_thm(t_rule)

        # 8. Top-level per-mode `step_ws_refines_{tag}`
        t_step = f'step_ws_refines_{tag}'
        c_unc = 'c' if atomic_rb else '{ c with nowMs := nowMs }'
        lines.extend([
            f'theorem {t_step} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
            f'    (ev : Nat) (args : List CExtVal) (fields : TypedIR.Values)',
            f'    (hrel : ExtStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 nowMs)',
            f'    (hle : s.now ≤ nowMs)',
            f'    (hev : ev < {num_events})',
            f'    (hargs : argsMatchesIR ev args fields) :',
            f'    (∃ c\' emits ruleIdx b,',
            f'      evalExtStepWs {cfg_n} {mod_n} c nowMs ev args = some (FSA_OK, c\', emits, ruleIdx) ∧',
            f'      dispatch Approved.model s ev fields nowMs = .ok b ∧',
            f'      ExtStateRelM c\' b.after ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers b.after ∧',
            f'      emitsMatchIR emits (b.trace.flatMap Transition.emitted)) ∨',
            f'    (∃ ruleIdx,',
            f'      evalExtStepWs {cfg_n} {mod_n} c nowMs ev args = some (-FSA_ERR_UNCOVERED, {c_unc}, [], ruleIdx) ∧',
            f'      enabled Approved.model {{ s with now := nowMs }} ev fields = []) ∨',
            f'    (∃ c\' ruleIdx,',
            f'      evalExtStepWs {cfg_n} {mod_n} c nowMs ev args = some (-FSA_ERR_BYTE_CAP, c\', [], ruleIdx) ∧',
            f'      {"c\' = c" if atomic_rb else "True"}) := by',
            f'  have hst_mem := hadm.state',
            f'  simp only [Approved.declaredStates, List.mem_cons, List.not_mem_nil, or_false] at hst_mem',
            f'  have hev_cases : ' + ' ∨ '.join(f'ev = {ei}' for ei in range(num_events)) + ' := by omega',
            f'  have hst_cases : ' + ' ∨ '.join(f's.state = {si}' for si in range(num_states)) + ' := hst_mem',
            f'  rcases hst_cases with ' + ' | '.join(f'hst' for _ in range(num_states)),
        ])
        for si in range(num_states):
            lines.append(f'  · rcases hev_cases with ' + ' | '.join(f'hev_eq' for _ in range(num_events)))
            for ei in range(num_events):
                lines.append(f'    · subst hev_eq')
                lines.append(f'      simp only [show (({ei} : Nat) : Int) = ({ei} : Int) from rfl]')
                bid = se_bkt[si][ei]
                if bid < 0:
                    lines.extend([
                        f'      right; left',
                        f'      refine ⟨-1, ?_, ?_⟩',
                        f'      ·',
                        *_unpack_rel('        '),
                        *_unpack_args('        ', ei),
                        f'        have hnorm : fsaNormExtEventArgs {mod_n} {ei} args = FSA_OK := by',
                        f'          rw [hargs_eq]; unfold fsaNormExtEventArgs {mod_n}; simp [fsaNormExtEventArgs.chk, FSA_OK, FSA_ERR_BYTE_CAP{"".join(f", hbd{fi}" for fi in range(len(ev_kinds[ei])))}]; try omega',
                        f'        have hnotlt : ¬ nowMs < c.nowMs := by omega',
                        f'        have hst_lt : c.state < {mod_n}.numStates := by rw [hrel_st, hst]; decide',
                        f'        have hev_lt : ({ei} : Int) < Int.ofNat {mod_n}.numEvents := by decide',
                        f'        have hbid : (({mod_n}.seBkt.getD c.state []).getD ({ei} : Int).toNat (-1)) = (-1 : Int) := by rw [hrel_st, hst]; decide',
                        f'        have hrb : {cfg_n}.atomicRollback = {"true" if atomic_rb else "false"} := rfl',
                        f'        have hcc : {cfg_n}.checkConflicts = {"true" if check_conf else "false"} := rfl',
                        f'        have hge_ev : ({ei} : Int) ≥ 0 := by decide',
                        f'        have hbid_neg : ¬ ((-1 : Int) ≥ 0) := by decide',
                        f'        unfold evalExtStepWs evalExtFire',
                        f'        rw [hnorm]',
                        f'        simp only [hnotlt, hst_lt, hev_lt, hge_ev, hbid, hbid_neg, hrb, hcc, FSA_OK, FSA_ERR_UNCOVERED, and_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]',
                        f'        simp [FSA_OK, FSA_ERR_UNCOVERED, hrb]',
                        f'      · unfold enabled',
                        f'        simp [Approved.model, ' + ', '.join(f'Approved.rule_{k}' for k in range(len(rules))) + f', hst]',
                    ])
                else:
                    rlist = bkt_rules[bkt_off[bid]:bkt_off[bid] + bkt_len[bid]]
                    assert len(rlist) == 1
                    ri = rlist[0]
                    gi = rule_gidx[ri]
                    has_cap_risk = _action_has_byte_cap_risk(
                        pm['parsed_bodies']['run_action']['actions'][rule_aidx[ri]],
                        pm['parsed_bodies'],
                    )
                    lines.append(f'      by_cases hg : FormalSpecAgent.TypedMachine.eval {{ s with now := nowMs }} fields Approved.rule_{ri}.guard = true')
                    if has_cap_risk:
                        lines.extend([
                            f'      · rcases rule_{ri}_refines_{tag} c s nowMs args fields hrel hadm hni64 hle hst hargs hg with ⟨c\', emits, b, hs, hd, hr, he⟩ | ⟨c\', hs, hrb⟩',
                            f'        · left; exact ⟨c\', emits, {ri}, b, hs, hd, hr, admitted_of_dispatch_ok s {ei} fields nowMs b hrel.2.2.2.1 hle (by simp [Approved.model]) hd, he⟩',
                            f'        · right; right; exact ⟨c\', {ri}, hs, hrb⟩',
                        ])
                    else:
                        lines.extend([
                            f'      · rcases rule_{ri}_refines_{tag} c s nowMs args fields hrel hadm hni64 hle hst hargs hg with ⟨c\', emits, b, hs, hd, hr, he⟩',
                            f'        left; exact ⟨c\', emits, {ri}, b, hs, hd, hr, admitted_of_dispatch_ok s {ei} fields nowMs b hrel.2.2.2.1 hle (by simp [Approved.model]) hd, he⟩',
                        ])
                    g_ir = rules[ri].get('guard')
                    is_uncond = (g_ir is None or g_ir is True or g_ir == {'bool': True})
                    if is_uncond:
                        lines.append(f'      · exact False.elim (hg (by simp [Approved.rule_{ri}, {ir_simp}FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedIR.eval]))')
                    else:
                        lines.extend([
                            f'      · right; left',
                            f'        have hgf : FormalSpecAgent.TypedMachine.eval {{ s with now := nowMs }} fields Approved.rule_{ri}.guard = false := Bool.eq_false_iff.mpr hg',
                            f'        refine ⟨-1, ?_, ?_⟩',
                            f'        ·',
                            *_unpack_rel('          '),
                            *_unpack_invs('          '),
                            *_unpack_args('          ', ei),
                            f'          have hgs := hgf',
                            f'          simp only [Approved.rule_{ri}, {ir_simp}FormalSpecAgent.TypedMachine.eval] at hgs',
                            f'          (try dsimp only [FormalSpecAgent.TypedIR.Value] at hgs)',
                            f'          (try simp only [{eval_prop_simps}] at hgs)',
                            f'          (try simp only [FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedIR.Value, Int.ofNat_eq_natCast, List.length_eq_zero_iff] at hgs)',
                            f'          have hnorm : fsaNormExtEventArgs {mod_n} {ei} args = FSA_OK := by',
                            f'            rw [hargs_eq]; unfold fsaNormExtEventArgs {mod_n}; simp [fsaNormExtEventArgs.chk, FSA_OK, FSA_ERR_BYTE_CAP{"".join(f", hbd{fi}" for fi in range(len(ev_kinds[ei])))}]; try omega',
                            f'          have hnotlt : ¬ nowMs < c.nowMs := by omega',
                            f'          have hg_f : evalExtGuard {cfg_n} {mod_n} {{ c with nowMs := nowMs }} (argsToEnv args) FSA_OK {gi} = some (false, FSA_OK) := by',
                            f'            rw [hargs_eq]',
                            f'            simp only [evalExtGuard, {mod_n}, {c_eval_simps}, FSA_OK, List.getElem?_cons_zero, List.getElem?_cons_succ, bind, Option.bind_some, Option.bind_none, bind_ite_option, ite_ne_zero_one_zero, ite_eq_zero_one_zero, ite_bne_zero_one_zero, ite_beq_zero_one_zero, Bool.false_eq_true, Bool.true_eq_false, bne_self_eq_false, beq_self_eq_true, bne_iff_ne, beq_iff_eq, Int.ofNat_eq_natCast, ↓reduceIte' + ''.join(f', hsv{i}' for i in range(num_svars)) + ''.join(f', hbv{i}' for i in range(num_bvars)) + ']',
                            f'            repeat\' (first | rfl | split)',
                            f'            try all_goals (first | rfl | (simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_false_iff_not, and_true]; omega) | omega | (exfalso; (try simp only [Int.ofNat_eq_natCast] at *); omega))',
                            f'          have hst_lt : c.state < {mod_n}.numStates := by rw [hrel_st, hst]; decide',
                            f'          have hev_lt : ({ei} : Int) < Int.ofNat {mod_n}.numEvents := by decide',
                            f'          have hge_ev : ({ei} : Int) ≥ 0 := by decide',
                            f'          have hbid : (({mod_n}.seBkt.getD c.state []).getD ({ei} : Int).toNat (-1)) = {bid} := by rw [hrel_st, hst]; decide',
                            f'          have hbid_ge : ({bid} : Int) ≥ 0 := by decide',
                            f'          have hrlist : ({mod_n}.bktRules.drop ({mod_n}.bktOff.getD ({bid} : Int).toNat 0)).take ({mod_n}.bktLen.getD ({bid} : Int).toNat 0) = [{ri}] := by decide',
                            f'          have hrg : {mod_n}.ruleGidx.getD {ri} 0 = {gi} := by decide',
                            f'          have hrb : {cfg_n}.atomicRollback = {"true" if atomic_rb else "false"} := rfl',
                            f'          have hcc : {cfg_n}.checkConflicts = {"true" if check_conf else "false"} := rfl',
                            f'          unfold evalExtStepWs evalExtFire',
                            f'          rw [hnorm]',
                            f'          simp only [hnotlt, hst_lt, hev_lt, hge_ev, bne_self_eq_false, Bool.false_eq_true, and_self, ↓reduceIte, bind, Option.bind_some]',
                            f'          rw [hbid]',
                            f'          simp only [hbid_ge, ↓reduceIte]',
                            f'          rw [hrlist]',
                            f'          simp only [evalExtBucketAux, hrg, hg_f, bind, Option.bind_some]',
                            f'          simp only [evalExtBucketAux, hrb, hcc, FSA_OK, FSA_ERR_UNCOVERED, bne_self_eq_false, Bool.false_eq_true, show ((0 : Int) != 1) = true by decide, show ((-1 : Int) < 0) = true by decide, and_self, ↓reduceIte, bind, Option.bind_some]',
                            f'          simp [FSA_OK, FSA_ERR_UNCOVERED, hrb]',
                            f'        · unfold enabled',
                            f'          simp only [Approved.model, List.filter_cons, List.filter_nil, ' + ', '.join(f'Approved.rule_{k}' for k in range(len(rules))) + f', hst, beq_iff_eq, Bool.true_and, Bool.false_and, Nat.reduceEqDiff, decide_true, decide_false, ↓reduceIte]',
                            f'          have hgff := hgf; rw [hst] at hgff; unfold Approved.rule_{ri} at hgff; simp [hgff]',
                        ])
        lines.append('')
        _add_thm(t_step)

        # 9. Per-mode finite-trace `multi_step_trace_refines_{tag}`
        t_trace = f'multi_step_trace_refines_{tag}'
        lines.extend([
            f'def runExtTrace_{tag} (c : CExtMachine) (emAcc : List CEmit) :',
            f'    List (Int × Nat × List CExtVal × TypedIR.Values) →',
            f'    Option (Bool × CExtMachine × List CEmit × Int)',
            f'  | [] => some (true, c, emAcc, FSA_OK)',
            f'  | (nowMs, ev, args, _) :: rest => do',
            f'      let (rc, c\', ems, _) ← evalExtStepWs {cfg_n} {mod_n} c nowMs ev args',
            f'      if rc == FSA_OK then',
            f'        runExtTrace_{tag} c\' (emAcc ++ ems) rest',
            f'      else',
            f'        some (false, c\', emAcc, rc)',
            '',
            *(
                [
                    f'def runIRTrace (s : Snapshot) (emAcc : List TypedMachine.Message) :',
                    f'    List (Int × Nat × List CExtVal × TypedIR.Values) →',
                    f'    Option (Snapshot × List TypedMachine.Message)',
                    f'  | [] => some (s, emAcc)',
                    f'  | (nowMs, ev, _, fields) :: rest =>',
                    f'      match dispatch Approved.model s ev fields nowMs with',
                    f'      | .ok b => runIRTrace b.after (emAcc ++ b.trace.flatMap Transition.emitted) rest',
                    f'      | .error _ => none',
                    f'',
                    f'def validTraceFrom (now0 : Int) : List (Int × Nat × List CExtVal × TypedIR.Values) → Prop',
                    f'  | [] => True',
                    f'  | (nowMs, ev, args, fields) :: rest =>',
                    f'      inI64 nowMs ∧ now0 ≤ nowMs ∧ ev < {num_events} ∧ argsMatchesIR ev args fields ∧ validTraceFrom nowMs rest',
                    f'',
                ] if mode == ref_mode else []
            ),
            f'theorem {t_trace} (steps : List (Int × Nat × List CExtVal × TypedIR.Values))',
            f'    (c : CExtMachine) (s : Snapshot) (cEm : List CEmit) (iEm : List TypedMachine.Message)',
            f'    (hrel : ExtStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hem : emitsMatchIR cEm iEm)',
            f'    (hv : validTraceFrom s.now steps) :',
            f'    (∃ c\' s\' cEm\' iEm\',',
            f'      runExtTrace_{tag} c cEm steps = some (true, c\', cEm\', FSA_OK) ∧',
            f'      runIRTrace s iEm steps = some (s\', iEm\') ∧',
            f'      ExtStateRelM c\' s\' ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers s\' ∧',
            f'      emitsMatchIR cEm\' iEm\') ∨',
            f'    (∃ c\' cEm\' iEm\' rc,',
            f'      runExtTrace_{tag} c cEm steps = some (false, c\', cEm\', rc) ∧',
            f'      (rc = -FSA_ERR_UNCOVERED ∨ rc = -FSA_ERR_BYTE_CAP) ∧',
            f'      emitsMatchIR cEm\' iEm\') := by',
            f'  induction steps generalizing c s cEm iEm with',
            f'  | nil =>',
            f'    left; exact ⟨c, s, cEm, iEm, rfl, rfl, hrel, hadm, hem⟩',
            f'  | cons hd rest ih =>',
            f'    rcases hd with ⟨nowMs, ev, args, fields⟩',
            f'    rcases hv with ⟨hni64, hle, hev, hargs, hv_rest⟩',
            f'    rcases {t_step} c s nowMs ev args fields hrel hadm hni64 hle hev hargs with ⟨c1, ems1, r1, b1, hs1, hd1, hr1, ha1, he1⟩ | ⟨r1, hs1, _⟩ | ⟨c1, r1, hs1, _⟩',
            f'    · have hnow1 : b1.after.now = nowMs := by',
            f'        unfold dispatch at hd1',
            f'        have hadv := advance_no_timers s nowMs hrel.2.2.2.1 hle',
            f'        have hev_mem : ev ∈ Approved.model.externalEvents := by simp [Approved.model]; omega',
            f'        simp only [hev_mem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadv, external, hrel.2.2.2.1, nextTimer, List.foldl_nil, show ¬ nowMs < nowMs by omega] at hd1',
            f'        rw [← hrel.2.2.2.1] at hd1',
            f'        cases hf : fire Approved.model {{ s with now := nowMs }} ev fields none with',
            f'        | error _ => simp [hf] at hd1',
            f'        | ok t =>',
            f'          simp only [hf] at hd1; injection hd1 with hb; subst hb',
            f'          unfold fire at hf',
            f'          cases hen : enabled Approved.model {{ s with now := nowMs }} ev fields with',
            f'          | nil => simp [hen] at hf',
            f'          | cons r rs =>',
            f'            cases rs with',
            f'            | nil =>',
            f'              simp only [hen] at hf; unfold runRule at hf',
            f'              cases hw : work r.actions (withoutFiring {{ s with now := nowMs }} none) fields [] with',
            f'              | error _ => simp [hw] at hf',
            f'              | ok p =>',
            f'                simp only [hw] at hf; split at hf',
            f'                · injection hf with ht; subst ht',
            f'                  exact work_preserves_now r.actions _ p.1 fields [] p.2 hw',
            f'                · simp at hf',
            f'            | cons _ _ => simp [hen] at hf',
            f'      have hrc : runExtTrace_{tag} c cEm ((nowMs, ev, args, fields) :: rest) = runExtTrace_{tag} c1 (cEm ++ ems1) rest := by',
            f'        simp only [runExtTrace_{tag}, hs1, FSA_OK, beq_self_eq_true, ↓reduceIte, bind, Option.bind_some]',
            f'      have hri : runIRTrace s iEm ((nowMs, ev, args, fields) :: rest) = runIRTrace b1.after (iEm ++ b1.trace.flatMap Transition.emitted) rest := by',
            f'        simp only [runIRTrace, hd1]',
            f'      rw [hrc, hri]',
            f'      rcases ih c1 b1.after (cEm ++ ems1) (iEm ++ b1.trace.flatMap Transition.emitted) hr1 ha1 (emitsMatchIR_append hem he1) (hnow1 ▸ hv_rest) with H | ⟨c\', cEm\', iEm\', rc, hrt, hrc_eq, hem\'⟩',
            f'      · left; exact H',
            f'      · right; exact ⟨c\', cEm\', iEm\', rc, hrt, hrc_eq, hem\'⟩',
            f'    · right; refine ⟨{c_unc}, cEm, iEm, -FSA_ERR_UNCOVERED, ?_, Or.inl rfl, hem⟩',
            f'      simp only [runExtTrace_{tag}, hs1, FSA_OK, FSA_ERR_UNCOVERED, show ((-5 : Int) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]',
            f'    · right; refine ⟨c1, cEm, iEm, -FSA_ERR_BYTE_CAP, ?_, Or.inr rfl, hem⟩',
            f'      simp only [runExtTrace_{tag}, hs1, FSA_OK, FSA_ERR_BYTE_CAP, show ((-2 : Int) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]',
            '',
        ])
        _add_thm(t_trace)

    # 10. Cross-mode `strict_fast_obs_equiv`
    if modes == ['system-fast', 'system-strict']:
        t_equiv = 'strict_fast_obs_equiv'
        lines.extend([
            f'theorem {t_equiv} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
            f'    (ev : Nat) (args : List CExtVal) (fields : TypedIR.Values)',
            f'    (hrel : ExtStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 nowMs)',
            f'    (hle : s.now ≤ nowMs)',
            f'    (hev : ev < {num_events})',
            f'    (hargs : argsMatchesIR ev args fields) :',
            f'    (∀ cF emitsF rF cS emitsS rS,',
            f'      evalExtStepWs cfg_fast cModule_fast c nowMs ev args = some (FSA_OK, cF, emitsF, rF) →',
            f'      evalExtStepWs cfg_strict cModule_strict c nowMs ev args = some (FSA_OK, cS, emitsS, rS) →',
            f'      ∃ b, dispatch Approved.model s ev fields nowMs = .ok b ∧',
            f'           ExtStateRelM cF b.after ∧ ExtStateRelM cS b.after ∧',
            f'           cF.state = cS.state ∧ cF.nowMs = cS.nowMs ∧ emitsF = emitsS) ∧',
            f'    (∀ cF emitsF rF rS,',
            f'      evalExtStepWs cfg_fast cModule_fast c nowMs ev args = some (FSA_OK, cF, emitsF, rF) →',
            f'      evalExtStepWs cfg_strict cModule_strict c nowMs ev args = some (-FSA_ERR_UNCOVERED, c, [], rS) → False) ∧',
            f'    (∀ cS emitsS rS rF,',
            f'      evalExtStepWs cfg_strict cModule_strict c nowMs ev args = some (FSA_OK, cS, emitsS, rS) →',
            f'      evalExtStepWs cfg_fast cModule_fast c nowMs ev args = some (-FSA_ERR_UNCOVERED, {{ c with nowMs := nowMs }}, [], rF) → False) := by',
            f'  have hF := step_ws_refines_fast c s nowMs ev args fields hrel hadm hni64 hle hev hargs',
            f'  have hS := step_ws_refines_strict c s nowMs ev args fields hrel hadm hni64 hle hev hargs',
            f'  refine ⟨?_, ?_, ?_⟩',
            f'  · intro cF emitsF rF cS emitsS rS hsF hsS',
            f'    rcases hF with ⟨cF\', emF\', rF\', bF, h1F, hdF, hrF, _, heF⟩ | ⟨rF\', h1F, _⟩ | ⟨cF\', rF\', h1F, _⟩',
            f'    · rcases hS with ⟨cS\', emS\', rS\', bS, h1S, hdS, hrS, _, heS⟩ | ⟨rS\', h1S, _⟩ | ⟨cS\', rS\', h1S, _⟩',
            f'      · rw [hsF] at h1F; simp only [Option.some.injEq, Prod.mk.injEq] at h1F; rcases h1F with ⟨_, hcF, hemF, _⟩',
            f'        rw [hsS] at h1S; simp only [Option.some.injEq, Prod.mk.injEq] at h1S; rcases h1S with ⟨_, hcS, hemS, _⟩',
            f'        subst hcF; subst hemF; subst hcS; subst hemS',
            f'        rw [hdF] at hdS; injection hdS with hb; subst hb',
            f'        exact ⟨bF, hdF, hrF, hrS, hrF.1.trans hrS.1.symm, hrF.2.1.trans hrS.2.1.symm, emitsMatchIR_eq heF heS⟩',
            f'      · rw [hsS] at h1S; simp [FSA_OK, FSA_ERR_UNCOVERED] at h1S',
            f'      · rw [hsS] at h1S; simp [FSA_OK, FSA_ERR_BYTE_CAP] at h1S',
            f'    · rw [hsF] at h1F; simp [FSA_OK, FSA_ERR_UNCOVERED] at h1F',
            f'    · rw [hsF] at h1F; simp [FSA_OK, FSA_ERR_BYTE_CAP] at h1F',
            f'  · intro cF emitsF rF rS hsF hsS',
            f'    rcases hF with ⟨_, _, _, bF, h1F, hdF, _, _, _⟩ | ⟨_, h1F, _⟩ | ⟨_, _, h1F, _⟩',
            f'    · rcases hS with ⟨_, _, _, _, h1S, _, _, _, _⟩ | ⟨_, h1S, henS⟩ | ⟨_, _, h1S, _⟩',
            f'      · rw [hsS] at h1S; simp [FSA_OK, FSA_ERR_UNCOVERED] at h1S',
            f'      · exact dispatch_ok_ne_enabled_nil s ev fields nowMs bF hrel.2.2.2.1 hle (by simp [Approved.model]; omega) hdF henS',
            f'      · rw [hsS] at h1S; simp [FSA_ERR_UNCOVERED, FSA_ERR_BYTE_CAP] at h1S',
            f'    · rw [hsF] at h1F; simp [FSA_OK, FSA_ERR_UNCOVERED] at h1F',
            f'    · rw [hsF] at h1F; simp [FSA_OK, FSA_ERR_BYTE_CAP] at h1F',
            f'  · intro cS emitsS rS rF hsS hsF',
            f'    rcases hS with ⟨_, _, _, bS, h1S, hdS, _, _, _⟩ | ⟨_, h1S, _⟩ | ⟨_, _, h1S, _⟩',
            f'    · rcases hF with ⟨_, _, _, _, h1F, _, _, _, _⟩ | ⟨_, h1F, henF⟩ | ⟨_, _, h1F, _⟩',
            f'      · rw [hsF] at h1F; simp [FSA_OK, FSA_ERR_UNCOVERED] at h1F',
            f'      · exact dispatch_ok_ne_enabled_nil s ev fields nowMs bS hrel.2.2.2.1 hle (by simp [Approved.model]; omega) hdS henF',
            f'      · rw [hsF] at h1F; simp [FSA_ERR_UNCOVERED, FSA_ERR_BYTE_CAP] at h1F',
            f'    · rw [hsS] at h1S; simp [FSA_OK, FSA_ERR_UNCOVERED] at h1S',
            f'    · rw [hsS] at h1S; simp [FSA_OK, FSA_ERR_BYTE_CAP] at h1S',
            '',
        ])
        _add_thm(t_equiv)

    lines.append('end TVProof\n')
    return '\n'.join(lines), theorems


def run_ext_bytes_tv_check(
    *,
    model_path: Path,
    model: dict[str, Any],
    c_source: Path,
    include_dirs: list[Path],
    config_mode: str,
    lean_bin: str,
    out_dir: Path,
    clang_bin: str = 'clang',
    module_id: str | None = None,
    extra_defines: list[str] | None = None,
    base_oleans_dir: Path | None = None,
) -> dict[str, Any]:
    """Run full M3b extended byte/emit translation validation against real `.c`/`.h` files."""
    from .tv_check import TVCheckError, _audit_no_sorry, _parse_axioms, _git_head_best_effort, _sha256_file, TV_MODULES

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
        if not parsed_by_mode[mode]['is_ext_bytes_subset']:
            raise TVCheckError(f'{c_source.name} is outside ext_bytes TV subset')

    ref_mode = modes[0]
    rt_header = next(
        (Path(hp) for hp in parsed_by_mode[ref_mode]['headers'] if Path(hp).name == 'fsa_lib_runtime.h'),
        None,
    )
    if rt_header is None:
        raise TVCheckError('Could not locate included fsa_lib_runtime.h in dependency scan')
    rt_defs = parse_runtime_subset_defs(rt_header, include_dirs=include_dirs, clang=clang_bin)

    out_dir.mkdir(parents=True)
    lean_dir = Path(__file__).resolve().parent / 'lean'
    base_oleans_p = Path(base_oleans_dir).resolve() if base_oleans_dir is not None else None
    tv_mods = (*TV_MODULES, 'TVExtCore') if 'TVExtCore' not in TV_MODULES else TV_MODULES
    if base_oleans_p is None:
        for mod in (*BASE_LEAN_MODULES, *tv_mods):
            shutil.copy2(lean_dir / f'{mod}.lean', out_dir / f'{mod}.lean')
        modules_to_build = (*BASE_LEAN_MODULES, *tv_mods, 'Approved', 'CArtifact', 'TVProof')
        lean_path_val = str(out_dir)
    else:
        for mod in (*BASE_LEAN_MODULES, *tv_mods):
            if not (base_oleans_p / f'{mod}.olean').is_file():
                raise TVCheckError(f'Missing precompiled {mod}.olean in --base-oleans {base_oleans_p}')
        modules_to_build = ('Approved', 'CArtifact', 'TVProof')
        lean_path_val = f'{out_dir}:{base_oleans_p}'

    approved_src, _ = lean_timed_contracts.render(model)
    (out_dir / 'Approved.lean').write_text(approved_src, encoding='utf-8')

    c_parts = ['import TVExtCore', '', 'namespace CArtifact', 'open FormalSpecAgent', 'open FormalSpecAgent.TVExtCore', '']
    for mode in modes:
        tag = 'fast' if mode == 'system-fast' else 'strict'
        c_parts.append(_render_ext_c_module_def(tag, parsed_by_mode[mode]))
    c_parts.append('end CArtifact\n')
    (out_dir / 'CArtifact.lean').write_text('\n'.join(c_parts), encoding='utf-8')

    proof_src, theorem_names = _render_ext_lean_proof_file(
        model=model,
        approved_src=approved_src,
        modes=modes,
        parsed_by_mode=parsed_by_mode,
    )
    _audit_no_sorry(proof_src, 'TVProof.lean')
    (out_dir / 'TVProof.lean').write_text(proof_src, encoding='utf-8')

    audit_src = 'import TVProof\n' + ''.join(f'#print axioms TVProof.{t}\n' for t in theorem_names)
    (out_dir / 'TVAudit.lean').write_text(audit_src, encoding='utf-8')

    env = dict(__import__('os').environ, LEAN_PATH=lean_path_val)
    for mod in modules_to_build:
        proc = subprocess.run(
            [lean_bin, '-o', f'{mod}.olean', f'{mod}.lean'],
            cwd=out_dir, env=env, capture_output=True, text=True, timeout=180, check=False,
        )
        if proc.returncode != 0:
            raise TVCheckError(f'Lean check failed in {mod}.lean (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}')

    aud_proc = subprocess.run(
        [lean_bin, 'TVAudit.lean'],
        cwd=out_dir, env=env, capture_output=True, text=True, timeout=60, check=False,
    )
    if aud_proc.returncode != 0:
        raise TVCheckError(f'Lean axiom audit failed:\n{aud_proc.stdout}\n{aud_proc.stderr}')
    axioms_map = _parse_axioms(aud_proc.stdout + '\n' + aud_proc.stderr, theorem_names)

    report = {
        'schema': 'fsa-tv-check-v1',
        'status': 'lean_proved',
        'subset': 'ext_bytes',
        'module': module_id or model_path.stem,
        'model_path': str(model_path),
        'model_sha256': _sha256_file(model_path),
        'c_source': str(c_source),
        'c_sha256': _sha256_file(c_source),
        'fsa_commit': _git_head_best_effort(Path(__file__).resolve().parents[1]),
        'modes': modes,
        'rules_total': len(model.get('transitions', [])),
        'rules_proved': len(model.get('transitions', [])),
        'commit_before_emit_verified': bool(parsed_by_mode[ref_mode]['parsed_bodies']['run_action']['commit_before_emit']),
        'theorems_proved': theorem_names,
        'axioms': axioms_map,
        'cert_sites': [],
        'resource_bounds': _collect_pack_nonneg_check_note(model),
        'runtime_contracts': EXT_RUNTIME_CONTRACTS,
        'runtime_header_sha256': rt_defs.get('header_sha256'),
        'tcb_and_assumptions': TCB_AND_ASSUMPTIONS,
        'evidence_buckets': {
            'lean_proved': len(theorem_names),
            'lean_proved_cert_sites': 0,
            'external_tool_proved': 0,
            'bounded': 0,
            'contract_dependent': len(EXT_RUNTIME_CONTRACTS),
            'unsupported': 0,
            'failed': 0,
            'not_run': 0,
        },
    }
    (out_dir / 'tv-report.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    md = [
        f'# Translation Validation Report: `{report["module"]}` (`ext_bytes`)',
        '',
        f'- Status: **`lean_proved`**',
        f'- Modes: `{", ".join(modes)}`',
        f'- Rules proved: **{report["rules_proved"]}/{report["rules_total"]}**',
        f'- Commit-before-emit verified: `{report["commit_before_emit_verified"]}`',
        f'- Theorems proved: **{len(theorem_names)}** (zero `sorry`, standard axioms only)',
        f'- Runtime contracts (`contract_dependent`): **{len(EXT_RUNTIME_CONTRACTS)}**',
    ]
    (out_dir / 'tv-summary.md').write_text('\n'.join(md) + '\n', encoding='utf-8')
    return report
