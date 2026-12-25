"""Generic M3c Translation Validation checker for timed extended EFSMs
(bytes variables, typed event fields, emit buffers, commit-before-emit,
guard memoization, timers, `strcmp` tie-breaking, and `fsa_rt_*_cert` sites).

Invoked by `tv_check.py` for modules where `is_ext_timed_subset` is true.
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
    {'symbol': 'fsa_rt_add_cert', 'status': 'lean_proved_callsite', 'lean_model': 'TVRuntime.fsaAddCertFast', 'note': 'Fast-mode unchecked add; every call site discharged overflow-free in Lean.'},
    {'symbol': 'fsa_rt_sub_cert', 'status': 'lean_proved_callsite', 'lean_model': 'TVRuntime.fsaSubCertFast', 'note': 'Fast-mode unchecked sub; every call site discharged overflow-free in Lean.'},
    {'symbol': 'strcmp', 'status': 'contract_dependent', 'lean_model': 'String.lt', 'note': 'POSIX C lexicographic string comparison on static ASCII timer_names.'},
]


def _lstr(s: str) -> str:
    return json.dumps(s)


def _llist_str(xs: list[str]) -> str:
    return '[' + ', '.join(_lstr(x) for x in xs) + ']'


class _TimedExtLowerer(_ExtLowerer):
    """Extends `_ExtLowerer` with `arm_timer`, `cancel_timer`, and `lead_skip` for `etmpl`."""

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
            elif sk == 'arm_timer':
                out.append(f'CExtStmt.armTimer {st["timer"]} ({self.lower_i(st["delay"], {})})')
            elif sk == 'cancel_timer':
                out.append(f'CExtStmt.cancelTimer {st["timer"]}')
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
        return '[' + ', '.join(out) + ']'


def _render_timed_c_module_def(tag: str, parsed: dict[str, Any]) -> str:
    pfx_u = parsed['module_prefix'].upper()
    m = parsed['build_config']['macros']
    sa = _macro_int(m, 'FSA_STRICT', 0) != 0
    cc = _macro_int(m, f'{pfx_u}_CHECK_CONFLICTS', 0) != 0
    rb = _macro_int(m, f'{pfx_u}_ATOMIC_ROLLBACK', 0) != 0
    ci = _macro_int(m, f'{pfx_u}_CHECK_INVARIANTS', 0) != 0
    tb = parsed['tables']
    pb = parsed['parsed_bodies']
    ti = pb['timer_info']
    low = _TimedExtLowerer(parsed)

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
        f'  numTimers := {ti["num_timers"]},',
        f'  timerEvents := {_llist_nat(ti["timer_events"])},',
        f'  timerNames := {_llist_str(ti["timer_names"])},',
        f'  dueGtStrict := {"true" if ti["due_gt_strict"] else "false"},',
        f'  tieBreakLt := {"true" if ti["tie_break_lt"] else "false"},',
        f'  maxTimerSteps := {ti["max_timer_steps"]},',
        f'  expiringCancelsActive := {"true" if ti["expiring_cancels_active"] else "false"},',
        f'}}',
        '',
    ])


def _action_risks(action_stmts: list[dict[str, Any]], pb: dict[str, Any]) -> tuple[bool, bool, bool]:
    """Return `(has_cap_risk, has_timer_arm, has_arith_cert)` for an action."""
    cap_ops = _action_cap_risk_ops(action_stmts, pb)
    has_arm = any(s['kind'] == 'arm_timer' for s in action_stmts)
    has_cert = any(
        s['kind'] == 'assign_svar' and s['value'].get('kind') == 'rt_arith' and s['value'].get('certified')
        for s in action_stmts
    )
    return bool(cap_ops), has_arm, has_cert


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
    ti_info = pb['timer_info']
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

    # Build state relation clauses (scalars + bytes + timers)
    sv_clauses = ' ∧ '.join(
        f'(c.svars {ci} = s.values.integers {gi} ∧ inI64 (c.svars {ci}))'
        for ci, gi in enumerate(svar_ir_slots)
    ) or 'True'
    bv_clauses = ' ∧ '.join(
        f'(c.bvars {ci} = s.values.buffers {gi} ∧ (c.bvars {ci}).length ≤ {bvar_caps[ci]})'
        for ci, gi in enumerate(bvar_ir_slots)
    ) or 'True'

    # Unpacking helpers for hrel
    sv_unpack = '\n'.join(
        f'  have hsv_{ci} : c.svars {ci} = s.values.integers {gi} ∧ inI64 (c.svars {ci}) := ' +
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
        'private theorem fsaConcatv_ok_err_eq (cap : Nat) (parts : List Bytes) (h : parts.flatten.length ≤ cap) :',
        '    fsaConcatv cap parts FSA_OK = (parts.flatten, FSA_OK) :=',
        '  fsaConcatv_ok cap parts h',
        '',
        'private theorem fsaConcatv_zero_ok (cap : Nat) (parts : List Bytes) (h : parts.flatten.length ≤ cap) :',
        '    fsaConcatv cap parts 0 = (parts.flatten, FSA_OK) :=',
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
        '    evalExtI cfg cap m env FSA_OK (.eqE a b) = some (if decide (va = vb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp [beq_iff_eq]',
        '',
        'private theorem evalExtI_le_bool {cfg : CExtRuntimeCfg} {cap : Nat} {m : CExtMachine} {env : CExtEnv}',
        '    {a b : CExtIExpr} {va vb : Int}',
        '    (ha : evalExtI cfg cap m env FSA_OK a = some (va, FSA_OK))',
        '    (hb : evalExtI cfg cap m env FSA_OK b = some (vb, FSA_OK)) :',
        '    evalExtI cfg cap m env FSA_OK (.leE a b) = some (if decide (va ≤ vb) then 1 else 0, FSA_OK) := by',
        '  unfold evalExtI; rw [ha]; dsimp only [Option.bind, Bind.bind]; rw [hb]; simp',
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
        f'def ExtTimedStateRelM (c : CExtMachine) (s : Snapshot) : Prop :=',
        f'  c.state = s.state ∧',
        f'  c.nowMs = s.now ∧',
        f'  inI64 c.nowMs ∧',
        f'  ({sv_clauses}) ∧',
        f'  ({bv_clauses}) ∧',
        f'  (s.timers.map TimerEntry.timer).Nodup ∧',
        f'  (∀ te ∈ s.timers, te.timer < {num_timers} ∧ c.active te.timer = true ∧ c.due te.timer = te.due ∧ inI64 (c.due te.timer)) ∧',
        f'  (∀ i, i < {num_timers} → c.active i = true → ∃ te ∈ s.timers, te.timer = i ∧ te.due = c.due i ∧ inI64 (c.due i))',
        '',
        'private theorem rel_set_now (c : CExtMachine) (s : Snapshot) (t : Int)',
        '    (hrel : ExtTimedStateRelM c s) (ht : inI64 t) :',
        '    ExtTimedStateRelM { c with nowMs := t } { s with now := t } := by',
        '  refine ⟨hrel.1, rfl, ht, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2⟩',
        '',
        'private theorem rel_cancel_timer (c : CExtMachine) (s : Snapshot) (ti : Nat)',
        f'    (hrel : ExtTimedStateRelM c s) (hti : ti < {num_timers}) :',
        '    ExtTimedStateRelM (setExtActive c ti false) (cancelTimer s ti) := by',
        '  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, filter_ne_nodup hrel.2.2.2.2.2.1, ?_, ?_⟩',
        '  · intro te hte',
        '    have ⟨hmem, hne⟩ := List.mem_filter.mp hte',
        '    have hneq : te.timer ≠ ti := by simpa using hne',
        '    have hr := hrel.2.2.2.2.2.2.1 te hmem',
        '    exact ⟨hr.1, by simp [setExtActive, hneq, hr.2.1], hr.2.2.1, hr.2.2.2⟩',
        '  · intro i hi hact',
        '    have hneq : i ≠ ti := by intro h; subst h; simp [setExtActive] at hact',
        '    simp [setExtActive, hneq] at hact',
        '    rcases hrel.2.2.2.2.2.2.2 i hi hact with ⟨te, hmem, hteq, hdue, hi64⟩',
        '    refine ⟨te, List.mem_filter.mpr ⟨hmem, by simpa [hteq] using hneq⟩, hteq, hdue, hi64⟩',
        '',
        'private theorem rel_arm_timer (c : CExtMachine) (s : Snapshot) (ti : Nat) (delay : Int)',
        f'    (hrel : ExtTimedStateRelM c s) (hti : ti < {num_timers})',
        '    (hpos : 0 < delay) (hsum : inI64 (c.nowMs + delay)) :',
        '    ExtTimedStateRelM (setExtTimer c ti true (c.nowMs + delay))',
        '      { s with timers := s.timers.filter (fun te => te.timer != ti) ++ [{ timer := ti, due := s.now + delay }] } := by',
        '  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, filter_append_nodup hrel.2.2.2.2.2.1, ?_, ?_⟩',
        '  · intro te hte',
        '    rcases List.mem_append.mp hte with hf | hs',
        '    · have ⟨hmem, hne⟩ := List.mem_filter.mp hf',
        '      have hneq : te.timer ≠ ti := by simpa using hne',
        '      have hr := hrel.2.2.2.2.2.2.1 te hmem',
        '      exact ⟨hr.1, by simp [setExtTimer, hneq, hr.2.1], by simp [setExtTimer, hneq, hr.2.2.1], by simp [setExtTimer, hneq, hr.2.2.2]⟩',
        "    · simp only [List.mem_singleton] at hs; subst hs",
        '      exact ⟨hti, by simp [setExtTimer], by simp [setExtTimer, hrel.2.1], by simp [setExtTimer, hsum]⟩',
        '  · intro i hi hact',
        '    by_cases heq : i = ti',
        '    · subst heq',
        '      exact ⟨{ timer := i, due := s.now + delay }, List.mem_append_right _ (List.mem_singleton_self _), rfl, by simp [setExtTimer, hrel.2.1], by simp [setExtTimer, hsum]⟩',
        '    · simp [setExtTimer, heq] at hact',
        '      rcases hrel.2.2.2.2.2.2.2 i hi hact with ⟨te, hmem, hteq, hdue, hi64⟩',
        '      refine ⟨te, List.mem_append_left _ (List.mem_filter.mpr ⟨hmem, by simpa [hteq] using heq⟩), hteq, by simp [setExtTimer, heq, hdue], by simp [setExtTimer, heq, hi64]⟩',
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
        f'    ∀ ti, ti < {num_timers} → (ti ∈ s.timers.map TimerEntry.timer ↔ c.active ti = true) := by',
        '  intro ti hti',
        '  constructor',
        '  · intro hm; rcases List.mem_map.mp hm with ⟨te, hte, hteq⟩',
        '    rw [← hteq]; exact (hrel.2.2.2.2.2.2.1 te hte).2.1',
        '  · intro hact; rcases hrel.2.2.2.2.2.2.2 ti hti hact with ⟨te, hte, hteq, _, _⟩',
        '    exact List.mem_map.mpr ⟨te, hte, hteq⟩',
        '',
    ]

    # Build `argsMatchesIR` per event schema
    ev_cases: list[str] = []
    for ei, krow in enumerate(ev_kinds):
        binds = []
        checks = []
        for fi, k in enumerate(krow):
            if k == 0:
                binds.append(f'CExtVal.int v{fi}')
                checks.append(f'(fields.integers {fi} = v{fi} ∧ inI64 v{fi})')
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
            return f'({lp[0]} ∧ {rp[0]})', f'⟨{lp[1]}, {rp[1]}⟩', f'(by simp only [TypedIR.eval, Bool.and_eq_true]; exact ⟨{lp[2]}, {rp[2]}⟩)'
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
                conv = f'(by simp only [TypedIR.eval, TypedIR.getValue, Value]; exact decide_eq_true (Int.ofNat_le.mpr (by omega)))'
                return prop, pf, conv
            if not lhs[1] and not rhs[1]:
                prop = f'({lhs[0]} ≤ {rhs[0]})' if op == 'le' else f'({rhs[0]} ≤ {lhs[0]})'
                pf = f'(by have _ht := {lem} {hname}; simp only [TypedIR.eval, TypedIR.getValue, Value] at _ht; exact _ht)'
                conv = f'(by simp only [TypedIR.eval, TypedIR.getValue, Value]; exact decide_eq_true (by omega))'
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

        # `timer_names_sorted`: proves `i < j ↔ timerNames[i] < timerNames[j]`
        lines.extend([
            f'theorem {t_cbe} (m m\' : CExtMachine) (env : CExtEnv) (err err\' : Int) (aidx nextSt : Nat) (emits : List CEmit)',
            f'    (hrun : evalExtRunAction cfg_{tag} cModule_{tag} m env err aidx nextSt = some (false, m\', emits, err\')) :',
            f'    emits = [] :=',
            f'  commit_before_emit_empty_on_err cfg_{tag} cModule_{tag} m m\' env err err\' aidx nextSt emits rfl hrun',
            '',
            f'theorem {t_due} : cModule_{tag}.dueGtStrict = true := rfl',
            f'theorem {t_tie} : cModule_{tag}.tieBreakLt = true := rfl',
            f'theorem {t_exp} : cModule_{tag}.expiringCancelsActive = true := rfl',
            '',
            f'theorem {t_tsort} : ∀ i j, i < {num_timers} → j < {num_timers} → (i < j ↔ cModule_{tag}.timerNames.getD i "" < cModule_{tag}.timerNames.getD j "") := by',
            f'  intro i j hi hj',
            f'  have hi_c : ' + ' ∨ '.join(f'i = {k}' for k in range(num_timers)) + ' := by omega',
            f'  have hj_c : ' + ' ∨ '.join(f'j = {k}' for k in range(num_timers)) + ' := by omega',
            f'  rcases hi_c with ' + ' | '.join('rfl' for _ in range(num_timers)) + '; all_goals (rcases hj_c with ' + ' | '.join('rfl' for _ in range(num_timers)) + '; all_goals (simp [cModule_' + tag + ', List.getD_eq_getElem?_getD]; try decide))',
            '',
            f'theorem {t_tev} : ∀ ti, ti < {num_timers} → cModule_{tag}.timerEvents.getD ti 0 = Approved.model.timerEvents ti := by',
            f'  intro ti hti',
            f'  have h_c : ' + ' ∨ '.join(f'ti = {k}' for k in range(num_timers)) + ' := by omega',
            f'  rcases h_c with ' + ' | '.join('rfl' for _ in range(num_timers)) + '; all_goals rfl',
            '',
            f'theorem {t_init} :',
            f'    ExtTimedStateRelM zeroCExtMachine Approved.initial ∧',
            f'    evalExtInvs cfg_{tag} cModule_{tag}.byteCap zeroCExtMachine emptyEnv FSA_OK cModule_{tag}.invariants = some (true, FSA_OK) := by',
            f'  refine ⟨?_, ?_⟩',
            f'  · refine ⟨rfl, rfl, by decide, ?_, ?_, by simp [Approved.initial], by simp [Approved.initial], by intro i hi ha; simp [zeroCExtMachine] at ha⟩',
            f'    · simp [zeroCExtMachine, Approved.initial, inI64, Int64Min, Int64Max]',
            f'    · simp [zeroCExtMachine, Approved.initial]',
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
                if k == 0:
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
            f'private theorem fsaNorm_ext_ok_{tag} (ev : Nat) (args : List CExtVal) (fields : TypedIR.Values)',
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
                lines.append(f'{p_ind}unfold fsaNormExtEventArgs cModule_{tag}')
                lines.append(f'{p_ind}have h1 : (Int.ofNat {ei} : Int) ≥ 0 := Int.natCast_nonneg _')
                lines.append(f'{p_ind}have h2 : ¬ (Int.ofNat {ei} : Int) ≥ Int.ofNat {num_events} := by decide')
                lines.append(f'{p_ind}simp only [h1, h2, int_toNat_lit, List.getD_eq_getElem?_getD, List.length_cons, List.length_nil, FSA_OK, fsaNormExtEventArgs.chk, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ne_eq, not_true_eq_false, false_or, ↓reduceIte]')
                lines.append(f'{p_ind}repeat\' (first | (split <;> try (exfalso; omega)) | rfl | omega)')
        lines.append('')

        # `pick_next_timer_refines_{tag}` and `next_due_ms_refines_{tag}`
        t_pick = f'pick_next_timer_refines_{tag}'
        t_ndue = f'next_due_ms_refines_{tag}'
        if num_timers not in (1, 2):
            raise ValueError(f'tv_ext_timed_check currently supports num_timers in (1, 2), got {num_timers}')
        if num_timers == 1:
            lines.extend([
                f'theorem {t_pick} (c : CExtMachine) (s : Snapshot) (hrel : ExtTimedStateRelM c s) :',
                f'    match nextTimer s with',
                f'    | none => evalExtPickNextTimer cModule_{tag} c true = -1',
                f'    | some te => evalExtPickNextTimer cModule_{tag} c true = Int.ofNat te.timer ∧ c.due te.timer = te.due := by',
                f'  have hp_eq : evalExtPickNextTimer cModule_{tag} c true =',
                f'      if c.active 0 then (0 : Int) else -1 := by',
                f'    unfold evalExtPickNextTimer; rw [show cModule_{tag}.numTimers = 1 from rfl, show List.range 1 = [0] from rfl]',
                f'    simp only [List.foldl_cons, List.foldl_nil]; cases c.active 0 <;> simp',
                f'  rw [hp_eq]',
                f'  cases hn : nextTimer s with',
                f'  | none =>',
                f'    dsimp only; have hempty := nextTimer_none_imp_nil s hn',
                f'    have ha0 : c.active 0 = false := by',
                f'      cases h : c.active 0 with | false => rfl | true =>',
                f'      rcases hrel.2.2.2.2.2.2.2 0 (by decide) h with ⟨te, hm, _⟩; simp [hempty] at hm',
                f'    simp [ha0]',
                f'  | some te =>',
                f'    dsimp only; rcases nextTimer_optimal s te hn with ⟨hmem, _⟩',
                f'    have hr := hrel.2.2.2.2.2.2.1 te hmem',
                f'    have ht0 : te.timer = 0 := by omega',
                f'    have hta : c.active 0 = true := by simpa [ht0] using hr.2.1',
                f'    have htd : c.due 0 = te.due := by simpa [ht0] using hr.2.2.1',
                f'    rw [ht0]; simp [hta, htd]',
                '',
                f'theorem {t_ndue} (c : CExtMachine) (s : Snapshot) (hrel : ExtTimedStateRelM c s) :',
                f'    match nextTimer s with',
                f'    | none => evalExtNextDueMs cModule_{tag} c = -1',
                f'    | some te => evalExtNextDueMs cModule_{tag} c = te.due := by',
                f'  have hp_eq : evalExtPickNextTimer cModule_{tag} c false =',
                f'      if c.active 0 then (0 : Int) else -1 := by',
                f'    unfold evalExtPickNextTimer; rw [show cModule_{tag}.numTimers = 1 from rfl, show List.range 1 = [0] from rfl]',
                f'    simp only [List.foldl_cons, List.foldl_nil]; cases c.active 0 <;> simp',
                f'  unfold evalExtNextDueMs; rw [hp_eq]',
                f'  cases hn : nextTimer s with',
                f'  | none =>',
                f'    have hempty := nextTimer_none_imp_nil s hn',
                f'    have ha0 : c.active 0 = false := by',
                f'      cases h : c.active 0 with | false => rfl | true =>',
                f'      rcases hrel.2.2.2.2.2.2.2 0 (by decide) h with ⟨te, hm, _⟩; simp [hempty] at hm',
                f'    simp [ha0]',
                f'  | some te =>',
                f'    rcases nextTimer_optimal s te hn with ⟨hmem, _⟩',
                f'    have hr := hrel.2.2.2.2.2.2.1 te hmem',
                f'    have ht0 : te.timer = 0 := by omega',
                f'    have hta : c.active 0 = true := by simpa [ht0] using hr.2.1',
                f'    have htd : c.due 0 = te.due := by simpa [ht0] using hr.2.2.1',
                f'    simp [hta, int_toNat_lit, htd]',
                '',
            ])
        else:
            lines.extend([
                f'theorem {t_pick} (c : CExtMachine) (s : Snapshot) (hrel : ExtTimedStateRelM c s) :',
                f'    match nextTimer s with',
                f'    | none => evalExtPickNextTimer cModule_{tag} c true = -1',
                f'    | some te => evalExtPickNextTimer cModule_{tag} c true = Int.ofNat te.timer ∧ c.due te.timer = te.due := by',
                f'  have h10 : ¬ (cModule_{tag}.timerNames.getD 1 "" < cModule_{tag}.timerNames.getD 0 "") :=',
                f'    fun h => by have := ({t_tsort} 1 0 (by decide) (by decide)).mpr h; omega',
                f'  have hp_eq : evalExtPickNextTimer cModule_{tag} c true =',
                f'      if c.active 0 then',
                f'        if c.active 1 then',
                f'          if c.due 1 < c.due 0 then (1 : Int) else (0 : Int)',
                f'        else (0 : Int)',
                f'      else if c.active 1 then (1 : Int) else -1 := by',
                f'    unfold evalExtPickNextTimer; rw [show cModule_{tag}.numTimers = 2 from rfl, show List.range 2 = [0, 1] from rfl, {t_tie}]',
                f'    simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]',
                f'    cases ha0 : c.active 0 <;> cases ha1 : c.active 1 <;> simp [ha0, ha1]',
                f'    by_cases hlt : c.due 1 < c.due 0',
                f'    · simp [hlt]',
                f'    · by_cases heq : c.due 1 = c.due 0',
                f'      · simp [hlt, heq, h10]; decide',
                f'      · simp [hlt, heq]',
                f'  rw [hp_eq]',
                f'  cases hn : nextTimer s with',
                f'  | none =>',
                f'    dsimp only',
                f'    have hempty := nextTimer_none_imp_nil s hn',
                f'    have ha0 : c.active 0 = false := by',
                f'      cases h : c.active 0 with | false => rfl | true =>',
                f'      rcases hrel.2.2.2.2.2.2.2 0 (by decide) h with ⟨te, hm, _⟩; simp [hempty] at hm',
                f'    have ha1 : c.active 1 = false := by',
                f'      cases h : c.active 1 with | false => rfl | true =>',
                f'      rcases hrel.2.2.2.2.2.2.2 1 (by decide) h with ⟨te, hm, _⟩; simp [hempty] at hm',
                f'    simp [ha0, ha1]',
                f'  | some te =>',
                f'    dsimp only',
                f'    rcases nextTimer_optimal s te hn with ⟨hmem, hopt⟩',
                f'    have hr := hrel.2.2.2.2.2.2.1 te hmem',
                f'    have ht01 : te.timer = 0 ∨ te.timer = 1 := by omega',
                f'    rcases ht01 with ht0 | ht1',
                f'    · have hta : c.active 0 = true := by simpa [ht0] using hr.2.1',
                f'      have htd : c.due 0 = te.due := by simpa [ht0] using hr.2.2.1',
                f'      rw [ht0]; simp only [hta, ↓reduceIte]',
                f'      cases ha1 : c.active 1 with',
                f'      | false => exact ⟨rfl, htd⟩',
                f'      | true =>',
                f'        rcases hrel.2.2.2.2.2.2.2 1 (by decide) ha1 with ⟨te1, hm1, h1t, h1d, _⟩',
                f'        have hle := hopt te1 hm1',
                f'        have hnotlt : ¬ c.due 1 < c.due 0 := by omega',
                f'        simp [hnotlt, htd]; omega',
                f'    · have hta : c.active 1 = true := by simpa [ht1] using hr.2.1',
                f'      have htd : c.due 1 = te.due := by simpa [ht1] using hr.2.2.1',
                f'      rw [ht1]; simp only [hta, ↓reduceIte]',
                f'      cases ha0 : c.active 0 with',
                f'      | false => exact ⟨rfl, htd⟩',
                f'      | true =>',
                f'        rcases hrel.2.2.2.2.2.2.2 0 (by decide) ha0 with ⟨te0, hm0, h0t, h0d, _⟩',
                f'        have hle := hopt te0 hm0',
                f'        have hlt : c.due 1 < c.due 0 := by omega',
                f'        simp [hlt, htd]; omega',
                '',
                f'theorem {t_ndue} (c : CExtMachine) (s : Snapshot) (hrel : ExtTimedStateRelM c s) :',
                f'    match nextTimer s with',
                f'    | none => evalExtNextDueMs cModule_{tag} c = -1',
                f'    | some te => evalExtNextDueMs cModule_{tag} c = te.due := by',
                f'  have hp_eq : evalExtPickNextTimer cModule_{tag} c false =',
                f'      if c.active 0 then',
                f'        if c.active 1 then',
                f'          if c.due 1 < c.due 0 then (1 : Int) else (0 : Int)',
                f'        else (0 : Int)',
                f'      else if c.active 1 then (1 : Int) else -1 := by',
                f'    unfold evalExtPickNextTimer; rw [show cModule_{tag}.numTimers = 2 from rfl, show List.range 2 = [0, 1] from rfl]',
                f'    simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte, Bool.false_and]',
                f'    cases ha0 : c.active 0 <;> cases ha1 : c.active 1 <;> simp [ha0, ha1]',
                f'  unfold evalExtNextDueMs; rw [hp_eq]',
                f'  cases hn : nextTimer s with',
                f'  | none =>',
                f'    have hempty := nextTimer_none_imp_nil s hn',
                f'    have ha0 : c.active 0 = false := by',
                f'      cases h : c.active 0 with | false => rfl | true =>',
                f'      rcases hrel.2.2.2.2.2.2.2 0 (by decide) h with ⟨te, hm, _⟩; simp [hempty] at hm',
                f'    have ha1 : c.active 1 = false := by',
                f'      cases h : c.active 1 with | false => rfl | true =>',
                f'      rcases hrel.2.2.2.2.2.2.2 1 (by decide) h with ⟨te, hm, _⟩; simp [hempty] at hm',
                f'    simp [ha0, ha1]',
                f'  | some te =>',
                f'    rcases nextTimer_optimal s te hn with ⟨hmem, hopt⟩',
                f'    have hr := hrel.2.2.2.2.2.2.1 te hmem',
                f'    have ht01 : te.timer = 0 ∨ te.timer = 1 := by omega',
                f'    rcases ht01 with ht0 | ht1',
                f'    · have hta : c.active 0 = true := by simpa [ht0] using hr.2.1',
                f'      have htd : c.due 0 = te.due := by simpa [ht0] using hr.2.2.1',
                f'      simp only [hta, ↓reduceIte]',
                f'      cases ha1 : c.active 1 with',
                f'      | false => simp [show (0 : Int) ≥ 0 by decide, int_toNat_lit, htd]',
                f'      | true =>',
                f'        rcases hrel.2.2.2.2.2.2.2 1 (by decide) ha1 with ⟨te1, hm1, _, h1d, _⟩',
                f'        have hle := hopt te1 hm1',
                f'        have hnotlt : ¬ c.due 1 < c.due 0 := by omega',
                f'        simp only [hnotlt, ↓reduceIte]; simp [show (0 : Int) ≥ 0 by decide, int_toNat_lit, htd]',
                f'    · have hta : c.active 1 = true := by simpa [ht1] using hr.2.1',
                f'      have htd : c.due 1 = te.due := by simpa [ht1] using hr.2.2.1',
                f'      simp only [hta, ↓reduceIte]',
                f'      cases ha0 : c.active 0 with',
                f'      | false => simp [show (1 : Int) ≥ 0 by decide, int_toNat_lit, htd]',
                f'      | true =>',
                f'        rcases hrel.2.2.2.2.2.2.2 0 (by decide) ha0 with ⟨te0, hm0, _, h0d, _⟩',
                f'        have hle := hopt te0 hm0',
                f'        have hlt : c.due 1 < c.due 0 := by omega',
                f'        simp only [hlt, ↓reduceIte]; simp [show (1 : Int) ≥ 0 by decide, int_toNat_lit, htd]',
                '',
            ])
        _add_thm(t_pick)
        _add_thm(t_ndue)

        # `evalExtInvs_{tag}_of_ir` (with `hinv'` BEFORE `hrel'` and `emptyEnv` unfolded!)
        parsed_m = parsed_by_mode[mode]
        pb_m = parsed_m['parsed_bodies']
        tb_m = parsed_m['tables']
        check_invs = _macro_int(parsed_m['build_config']['macros'], f'{pfx_u}_CHECK_INVARIANTS', 0) != 0
        lines.extend([
            f'private theorem evalExtInvs_{tag}_of_ir (c : CExtMachine) (s : Snapshot)',
            f'    (hinv\' : invariantsHold Approved.model s = true)',
            f'    (hrel\' : ExtTimedStateRelM c s) :',
            f'    evalExtInvs cfg_{tag} cModule_{tag}.byteCap c emptyEnv FSA_OK cModule_{tag}.invariants = some (true, FSA_OK) := by',
            f'  have hv_s : ∀ i, i < {num_svars} → _ := fun i hi => by trivial',
        ])
        lines.pop()  # drop dummy line
        sv_unp = [
            f'  have hsv_{ci} : c.svars {ci} = s.values.integers {gi} ∧ inI64 (c.svars {ci}) := ' +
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
        lines.extend(sv_unp + bv_unp)
        if hinv_extract_ok:
            n_invs = len(inv_list)
            lines.extend([
                f'  rcases hinv_to_facts s hinv\' with {hinv_rcases_pat}',
                f'  simp only [evalExtInvs, evalExtI, evalExtB, FSA_OK, cfg_{tag}, cModule_{tag}, emptyEnv, Option.bind, Bind.bind, bind_ite_option, ite_some_eq, ite_pair_eq, ite_bne_zero_one_zero, ite_beq_zero_one_zero, option_match_ite{", " + all_rws_i if all_rws_i else ""}]',
            ])
            if not check_invs or n_invs == 0:
                lines.append('  rfl')
            else:
                lines.append(f'  try simp only [ite_self, beq_iff_eq, bne_iff_ne, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, Bool.not_eq_true\', decide_eq_false_iff_not, decide_eq_true_eq, ge_iff_le, Int.ofNat_eq_natCast, ↓reduceIte]')
                lines.append('  refine congrArg some (Prod.ext ?_ ?_) <;> (')
                lines.append('    dsimp only')
                for _ in range(n_invs):
                    lines.append('    all_goals (try (first | rfl | (split <;> (try (first | rfl | omega | (rename_i _h; repeat (first | omega | (split at _h <;> omega))))))))')
                lines.append('    all_goals (try rfl))')
            lines.append('')
        else:
            lines.extend([
                f'  simp only [invariantsHold, Approved.model, {inv_ir_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context, TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast] at hinv\'',
                f'  try dsimp only [Value] at hinv\'',
                f'  try simp only [decide_eq_true_elim, decide_eq_false_elim, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast] at hinv\'',
                f'  simp only [evalExtInvs, evalExtI, evalExtB, FSA_OK, cfg_{tag}, cModule_{tag}, emptyEnv, Option.bind, Bind.bind, bind_ite_option, ite_some_eq, ite_pair_eq, ite_bne_zero_one_zero, ite_beq_zero_one_zero, option_match_ite{", " + all_rws_i if all_rws_i else ""}]',
                f'  try simp only [ite_self, beq_iff_eq, bne_iff_ne, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, Bool.not_eq_true\', decide_eq_false_iff_not, decide_eq_true_eq, ge_iff_le, Int.ofNat_eq_natCast, ↓reduceIte]',
                f'  all_goals (first | rfl | (refine congrArg some (Prod.ext ?_ ?_) <;> (repeat\' (first | rfl | omega | (split <;> first | rfl | omega | (exfalso; simp only [Value, decide_eq_true_eq, decide_eq_false_iff_not, Int.ofNat_eq_natCast, not_lt, not_le, ge_iff_le, show ¬((1 : Int) = 0) by decide] at *; omega))))))',
                '',
            ])

        # Helper lemma: `guard_matches_ir_{tag}_{gidx}` for EVERY guard (so bucket proofs are instant!)
        n_guards = len(pb_m['eval_guard']['guards'])
        # Map gidx -> representative rule index with that gidx
        gidx_to_rule: dict[int, int] = {}
        for ri, g in enumerate(tb_m['rule_gidx']):
            gidx_to_rule.setdefault(g, ri)

        def _emit_guard_eval_term(e: dict[str, Any]) -> str:
            """Deterministically emit a bottom-up Lean proof term for a C guard AST node."""
            helpers_m = pb_m['expr_helpers']
            byte_lits_m = pb_m['byte_literals']
            def _b(x: dict[str, Any]) -> str:
                k = x['kind']
                if k == 'bytes_empty':
                    return '(evalExtB_lit_eq ([] : Bytes))'
                if k == 'lit_bytes':
                    return f'(evalExtB_lit_eq {_lbytes(byte_lits_m[x["name"]][:x["len"]])})'
                if k == 'bvar':
                    return f'(evalExtB_bvar_eq {x["slot"]})'
                if k == 'ev_bytes':
                    return f'(evalExtB_evBytes_eq {x["slot"]})'
                if k == 'helper_call':
                    return _b(helpers_m[x['callee']]['expr'])
                raise ValueError(f'Unsupported byte expr in guard term: {x}')
            def _i(x: dict[str, Any]) -> str:
                k = x['kind']
                if k == 'int':
                    return f'(evalExtI_lit_eq {_lint(x["value"])})'
                if k == 'state_var':
                    return f'(evalExtI_svar_eq {x["slot"]})'
                if k == 'ev_i64':
                    return f'(evalExtI_evInt_eq {x["slot"]})'
                if k == 'bytes_len':
                    return f'(evalExtI_bytesLen_eq {_b(x["arg"])})'
                if k == 'helper_call':
                    return _i(helpers_m[x['callee']]['expr'])
                raise ValueError(f'Unsupported int expr in guard term: {x}')
            def _p(x: dict[str, Any]) -> str:
                k = x['kind']
                if k == 'int' and x['value'] == 1:
                    return 'evalExtI_lit_true'
                if k == 'unary' and x['op'] == 'not':
                    return f'(evalExtI_not_bool {_p(x["arg"])})'
                if k == 'binop':
                    op = x['op']
                    if op == 'and':
                        return f'(evalExtI_and_bool {_p(x["lhs"])} {_p(x["rhs"])})'
                    if op == 'or':
                        return f'(evalExtI_or_bool {_p(x["lhs"])} {_p(x["rhs"])})'
                    if op in ('eq', 'le', 'ge', 'lt'):
                        return f'(evalExtI_{op}_bool {_i(x["lhs"])} {_i(x["rhs"])})'
                if k == 'slice_eq':
                    return f'(evalExtI_sliceEq_bool {_b(x["lhs"])} {_b(x["rhs"])})'
                if k == 'helper_call':
                    h = helpers_m[x['callee']]
                    inner = _p(h['expr'])
                    if h['memo_slot'] is not None:
                        return f'(evalExtI_memo_bool {h["memo_slot"]} {inner})'
                    return inner
                raise ValueError(f'Unsupported bool expr in guard term: {x}')
            return _p(e)

        rule_gidx_g = tb_m['rule_gidx']
        for gi in range(n_guards):
            ri = gidx_to_rule[gi]
            ei = event_names.index(rules[ri]['event'])
            is_tmr = any(event_names.index(rules[rk]['event']) in timer_event_to_ti for rk in range(len(rules)) if rule_gidx_g[rk] == gi)
            args_ty = '[]' if is_tmr else 'args'
            env_expr = 'env' if is_tmr else '(argsToEnv args)'
            fields_expr = 'fields'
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
                        (f'CExtVal.int v{fi}' if k == 0 else f'CExtVal.bytes b{fi}')
                        for fi, k in enumerate(krow)
                    ) + ']'
                    g_env = f'(argsToEnv {g_args_lit})'
                else:
                    g_env = '(argsToEnv [])'
            else:
                ind = '  '
                g_env = 'env'
            g_term = _emit_guard_eval_term(pb_m['eval_guard']['guards'][gi])
            g_ir_simp = _scoped_ir_simp([f'rule_{ri}'])
            lines.extend([
                f'{ind}try (simp only [argsMatchesIR] at hargs)',
                f'{ind}have hgb := evalExtGuard_of_bool cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {g_env} {gi} _ _ rfl {g_term}',
                f'{ind}rw [hgb]; clear hgb',
                f'{ind}apply congrArg (fun x => some (x, FSA_OK))',
                f'{ind}simp only [argsToEnv, emptyEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, List.replicate, TypedMachine.eval, TypedMachine.context, Approved.rule_{ri}, {g_ir_simp}TypedIR.eval, TypedIR.getValue, equalValue_int_eq, equalValue_oct_eq{val_eq_suffix}]',
                f'{ind}try simp only [hargs]',
                f'{ind}try (exact rfl)',
                f'{ind}try (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true\', Bool.not_eq_false, Int.ofNat_eq_natCast, ge_iff_le, and_assoc]; exact Iff.rfl)',
            ])
            lines.append('')

        # Helper to render a scalar cert operand over `c`
        def _render_ext_cert_op(e: dict[str, Any]) -> str:
            k = e['kind']
            if k == 'int':
                return _lint(e['value'])
            if k == 'state_var':
                return f'(c.svars {e["slot"]})'
            if k == 'unary' and e['op'] == 'neg':
                return f'(-({_render_ext_cert_op(e["arg"])}))'
            if k == 'binop':
                op_sym = '+' if e['op'] == 'add' else '-'
                return f'(({_render_ext_cert_op(e["lhs"])}) {op_sym} ({_render_ext_cert_op(e["rhs"])}))'
            raise ValueError(f'Unsupported cert operand in ext_timed: {e}')

        # Per-rule cert-site safety theorems (fast mode only, once per cert site)
        if tag == 'fast':
            for ci_idx, cs in enumerate(cert_site_records):
                aidx = cs['aidx']
                ri_match = next(ri for ri, a in enumerate(tb_m['rule_aidx']) if a == aidx)
                op_sym = '+' if cs['op'] == 'add' else '-'
                fast_fn = 'fsaAddCertFast' if cs['op'] == 'add' else 'fsaSubCertFast'
                strict_fn = 'fsaAdd' if cs['op'] == 'add' else 'fsaSub'
                eq_thm = 'fsaAddCertFast_eq_fsaAdd' if cs['op'] == 'add' else 'fsaSubCertFast_eq_fsaSub'
                lhs_s = _render_ext_cert_op(cs['lhs'])
                rhs_s = _render_ext_cert_op(cs['rhs'])
                t_cert = f'cert_site_{ci_idx}_safe'
                lines.extend([
                    f'theorem {t_cert} (c : CExtMachine) (s : Snapshot) (nowMs : Int)',
                    f'    (hrel : ExtTimedStateRelM c s)',
                    f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
                    f'    (hg : TypedMachine.eval {{ s with now := nowMs }} zeroValues Approved.rule_{ri_match}.guard = true) :',
                    f'    inI64 {lhs_s} ∧',
                    f'    inI64 {rhs_s} ∧',
                    f'    inI64 ({lhs_s} {op_sym} {rhs_s}) ∧',
                    f'    {fast_fn} {lhs_s} {rhs_s} FSA_OK =',
                    f'    some ({strict_fn} {lhs_s} {rhs_s} FSA_OK) := by',
                ])
                lines.extend(sv_unpack.splitlines())
                c_ir_simp = _scoped_ir_simp([f'rule_{ri_match}'])
                lines.extend([
                    f'  have hinv := hadm.valid',
                    f'  simp only [invariantsHold, Approved.model, {inv_ir_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context, TypedIR.eval, TypedIR.getValue, equalValue_int_eq, equalValue_oct_eq, decide_eq_true_eq, Bool.not_eq_true\', decide_eq_false_iff_not, ge_iff_le] at hinv',
                    f'  simp only [Approved.rule_{ri_match}, {c_ir_simp}TypedMachine.eval, TypedMachine.context, TypedIR.eval, TypedIR.getValue, equalValue_int_eq, equalValue_oct_eq, decide_eq_true_eq, Bool.not_eq_true\', decide_eq_false_iff_not, ge_iff_le] at hg',
                    f'  have hbd : inI64 {lhs_s} ∧ inI64 {rhs_s} ∧ inI64 ({lhs_s} {op_sym} {rhs_s}) := by',
                    f'    unfold inI64 Int64Min Int64Max at *',
                    f'    refine ⟨by simp_all; try omega, by simp_all; try omega, by simp_all; try omega⟩',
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
            firing_lean = f'(some {firing_ti})' if is_tmr else 'none'
            env_expr = 'emptyEnv' if is_tmr else '(argsToEnv args)'
            fields_expr = 'zeroValues' if is_tmr else 'fields'
            c_base = f'(setExtActive {{ c with nowMs := nowMs }} {firing_ti} false)' if is_tmr else '{ c with nowMs := nowMs }'
            s_base = f'(cancelTimer {{ s with now := nowMs }} {firing_ti})' if is_tmr else '{ s with now := nowMs }'
            acts_ast = pb_m['run_action']['actions'][aidx]
            has_cap, has_arm, has_cert = _action_risks(acts_ast, pb_m)
            t_rule = f'rule_{ri}_refines_{tag}'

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
                lines.append(f'  have hsv_i64_{ci} : inI64 (s.values.integers {gi}) := hsv_{ci}.1 ▸ hsv_{ci}.2')
            for ci, gi in enumerate(bvar_ir_slots):
                lines.append(f'  have hbv_len_{ci} : (s.values.buffers {gi}).length ≤ {bvar_caps[ci]} := hbv_{ci}.1 ▸ hbv_{ci}.2')
            r_ir_simp = _scoped_ir_simp([f'rule_{ri}'])
            ri_inv_simp = _scoped_ir_simp([f'rule_{ri}'], include_invs=True)
            if hinv_extract_ok:
                lines.extend([
                    f'  have hinv := hinv_to_facts s hadm.valid',
                    f'  simp only [Approved.rule_{ri}, {r_ir_simp}TypedMachine.eval, TypedMachine.context, TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, decide_eq_true_eq, Bool.not_eq_true\', decide_eq_false_iff_not, ge_iff_le{val_eq_suffix}] at hg',
                    f'  try dsimp only [Value] at hg',
                    f'  try simp only [decide_eq_true_elim, decide_eq_false_elim, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true\', Bool.not_eq_false, Int.ofNat_eq_natCast, ge_iff_le] at hg',
                ])
            else:
                lines.extend([
                    f'  have hinv := hadm.valid',
                    f'  simp only [invariantsHold, Approved.model, {inv_ir_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context, TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true\', ge_iff_le] at hinv',
                    f'  try dsimp only [Value] at hinv',
                    f'  try simp only [decide_eq_true_elim, decide_eq_false_elim, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true\', Bool.not_eq_false, Int.ofNat_eq_natCast, ge_iff_le] at hinv',
                    f'  simp only [Approved.rule_{ri}, {r_ir_simp}TypedMachine.eval, TypedMachine.context, TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, decide_eq_true_eq, Bool.not_eq_true\', decide_eq_false_iff_not, ge_iff_le{val_eq_suffix}] at hg',
                    f'  try dsimp only [Value] at hg',
                    f'  try simp only [decide_eq_true_elim, decide_eq_false_elim, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true\', Bool.not_eq_false, Int.ofNat_eq_natCast, ge_iff_le] at hg',
                ])
            if not is_tmr:
                krow = ev_kinds[ei]
                lines.extend(_unpack_args_lines('  ', krow, prefix='v', bprefix='b'))
                ind = '  ' + '    ' * len(krow) + ('  ' if krow else '')
                if krow:
                    lines.append(f'{ind}simp only [argsMatchesIR] at hargs')
                    lines.append(f'{ind}try simp only [hargs] at hg')
                    lines.append(f'{ind}try simp only [decide_eq_true_eq, ge_iff_le] at hinv hg')
                    args_lit = '[' + ', '.join(
                        (f'CExtVal.int v{fi}' if k == 0 else f'CExtVal.bytes b{fi}')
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
                        eq_thm = 'fsaAddCertFast_eq_fsaAdd' if cs['op'] == 'add' else 'fsaSubCertFast_eq_fsaSub'
                        lines.append(f'{p_ind}have hcert_{c_k} := {eq_thm} {lhs_s} {rhs_s} {cert_pf} {cert_pf} {cert_pf}')
                        lines.append(f'{p_ind}try simp only [{val_eq_rws}] at hcert_{c_k}' if val_eq_rws else f'{p_ind}skip')
                        lines.append(f'{p_ind}rw [hcert_{c_k}.1]; dsimp only [Option.bind, Bind.bind]')
                    else:
                        no_ov = 'fsaAdd_no_overflow' if cs['op'] == 'add' else 'fsaSub_no_overflow'
                        lines.append(f'{p_ind}rw [{no_ov} _ _ {cert_pf}]; dsimp only [Option.bind, Bind.bind]')

            def _emit_ok_body(p_ind: str) -> None:
                # 1. Prove `hrel_b`
                lines.append(f'{p_ind}have hrel_b : ExtTimedStateRelM {c_base} {s_base} := ' +
                             (f'rel_cancel_timer _ _ {firing_ti} (rel_set_now c s nowMs hrel hni64) (by decide)'
                              if is_tmr else 'rel_set_now c s nowMs hrel hni64'))
                # 2. Construct concrete `snap`, `em`, `hwk`, `hinv_post`, and `ht_ok` directly via `runRule_of_work_ok`
                lines.append(f'{p_ind}have hwk_ex : ∃ snap em, work Approved.rule_{ri}.actions (withoutFiring {{ s with now := nowMs }} {firing_lean}) {fields_expr} [] = .ok (snap, em) ∧ snap.now = nowMs := by')
                lines.append(f'{p_ind}  simp only [Approved.rule_{ri}, withoutFiring, work, cancelTimer, armTimer{pos_delay_suffix}, ↓reduceIte]')
                lines.append(f'{p_ind}  exact ⟨_, _, rfl, by simp⟩')
                lines.append(f'{p_ind}rcases hwk_ex with ⟨snap0, em0, hwk, hsn⟩')
                lines.append(f'{p_ind}have hwk_s := hwk')
                lines.append(f'{p_ind}simp only [Approved.rule_{ri}, withoutFiring, work, cancelTimer, armTimer, TypedMachine.eval, TypedMachine.context, setValue{pos_delay_suffix}, ↓reduceIte, {r_ir_simp}TypedIR.eval, TypedIR.getValue{val_eq_suffix}] at hwk_s')
                lines.append(f'{p_ind}try simp only [hargs] at hwk_s')
                lines.append(f'{p_ind}injection hwk_s with hpair')
                lines.append(f'{p_ind}have hsnap_eq := congrArg Prod.fst hpair; have hem_eq := congrArg Prod.snd hpair; dsimp only at hsnap_eq hem_eq')
                lines.append(f'{p_ind}clear hpair')
                lines.append(f'{p_ind}have hinv_post : invariantsHold Approved.model {{ snap0 with state := Approved.rule_{ri}.target }} = true := by')
                lines.append(f'{p_ind}  rw [← hsnap_eq]')
                to_nat_lit_rws = ', '.join(f'show Int.toNat {n} = {n} from rfl' for n in sorted(set(bvar_caps + [0])))
                if hinv_extract_ok:
                    lines.append(f'{p_ind}  apply facts_to_hinv')
                    lines.append(f'{p_ind}  simp only [Approved.rule_{ri}, setValue, Value, {byte_slice_len_rws}, fsaSliceSub_len_le_count, List.length_take, List.length_drop, List.length_nil, byteSlice, int_toNat_lit, Int.toNat_natCast, {to_nat_lit_rws}, Nat.reduceEqDiff, ↓reduceIte{val_eq_suffix}]')
                    lines.append(f'{p_ind}  try simp only [hargs]')
                    lines.append(f'{p_ind}  repeat\' (apply And.intro)')
                    lines.append(f'{p_ind}  all_goals (revert hinv hg; simp only [Value, List.length_nil, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, Int.toNat_natCast, {to_nat_lit_rws}, and_assoc, and_imp]; intros; omega)')
                else:
                    lines.append(f'{p_ind}  simp only [invariantsHold, Approved.model, Approved.rule_{ri}, {ri_inv_simp}List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, TypedMachine.eval, TypedMachine.context, TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, decide_eq_true_eq, ge_iff_le, byteSlice, List.length_take, List.length_drop, Int.ofNat_eq_natCast, Nat.reduceEqDiff, ↓reduceIte{val_eq_suffix}]')
                    lines.append(f'{p_ind}  try simp only [hargs]')
                    lines.append(f'{p_ind}  repeat\' (apply And.intro)')
                    lines.append(f'{p_ind}  all_goals (try (first | rfl | decide | exact hinv.1 | exact hinv.2.1 | exact hinv.2.2.1 | exact hinv.2.2.2.1.1 | exact hinv.2.2.2.1.2 | exact hinv.2.2.2.2.1 | exact hinv.2.2.2.2.2))')
                    lines.append(f'{p_ind}  all_goals (try simp only [Value, {byte_slice_len_rws}, fsaSliceSub_len_le_count, List.length_take, List.length_drop, List.length_nil, byteSlice, int_toNat_lit, Int.toNat_natCast, {to_nat_lit_rws}, decide_eq_true_eq, ge_iff_le])')
                    lines.append(f'{p_ind}  all_goals (revert hinv hg; simp only [Value, List.length_nil, decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, Int.toNat_natCast, {to_nat_lit_rws}, and_assoc, and_imp]; intros; omega)')
                lines.append(f'{p_ind}have ht_ok := runRule_of_work_ok Approved.model {{ s with now := nowMs }} Approved.rule_{ri} {fields_expr} {ei} {firing_lean} _ _ hwk hinv_post')
                # 3. Collect exact `byte_const` literal values from `pb_m` for metavariable-free `fsaByteExtract_lit`
                bconsts: list[int] = []
                def _walk_bc(x: Any) -> None:
                    if isinstance(x, dict):
                        if x.get('kind') == 'byte_const' and isinstance(x.get('value'), int):
                            v = x['value']
                            if 0 <= v < 256 and v not in bconsts:
                                bconsts.append(v)
                        for vv in x.values():
                            _walk_bc(vv)
                    elif isinstance(x, list):
                        for vv in x:
                            _walk_bc(vv)
                _walk_bc(acts_ast)
                for et_d in pb_m.get('etmpls', {}).values():
                    _walk_bc(et_d)
                lit_rws = ', '.join(
                    f'show fsaByteExtract {v} 0 = ⟨{v}, by decide⟩ from fsaByteExtract_lit {v} (by decide)'
                    for v in sorted(bconsts)
                )
                nonneg_lit_rws = ', '.join(f'show (0 : Int) ≤ {v} by decide' for v in sorted(bconsts))
                # Dynamically derive nonnegativity facts for scalar vars and scalar event fields (used by packParts).
                nonneg_var_exprs: list[str] = [f'(s.values.integers {gi})' for gi in svar_ir_slots]
                if not is_tmr:
                    for fi, fk in enumerate(ev_kinds[ei]):
                        if fk == 0:
                            nonneg_var_exprs.append(f'v{fi}')
                lines.append(f'{p_ind}have hact_ok : ∃ c\' emits, evalExtRunAction cfg_{tag} cModule_{tag} {c_base} {env_expr_local} FSA_OK {aidx} {to_st} = some (true, c\', emits, FSA_OK) ∧ ExtTimedStateRelM c\' ({{ snap0 with state := Approved.rule_{ri}.target }}) ∧ emitsMatchIR emits em0 := by')
                if check_invs:
                    lines.append(f'{p_ind}  have hinv_p := hinv_post; rw [← hsnap_eq] at hinv_p')
                lines.append(f'{p_ind}  rw [← hsnap_eq, ← hem_eq]')
                lines.append(f'{p_ind}  try rw [← hsnap_eq] at hrel_b')
                lines.append(f'{p_ind}  unfold evalExtRunAction; dsimp only [cModule_{tag}, List.getElem?_cons_zero, List.getElem?_cons_succ]')
                lines.append(f'{p_ind}  simp only [evalExtStmts, evalExtFields, evalExtI, evalExtB, evalExtBList, evalExtPackList, setLocInt, setLocBytes, setExtSVar, setExtBVar, setExtActive, setExtTimer, argsToEnv, emptyEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_eq_getElem?_getD, Option.getD_some, Nat.reduceEqDiff, Nat.reduceLeDiff, Option.bind, Bind.bind, bind_ite_option, ite_some_eq, ite_pair_eq, ite_bne_zero_one_zero, ite_beq_zero_one_zero, Bool.not_eq_true\', cfg_{tag}, ↓reduceIte, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true{val_eq_suffix}]')
                lines.append(f'{p_ind}  try simp only [hargs]')
                _emit_cert_rws(p_ind + '  ')
                if nonneg_lit_rws:
                    lines.append(f'{p_ind}  try simp only [{nonneg_lit_rws}, ↓reduceIte, Option.bind, Bind.bind]')
                if has_cap:
                    for nv_i, nv_e in enumerate(nonneg_var_exprs):
                        lines.append(f'{p_ind}  try (have hnn_{nv_i} : (0 : Int) ≤ {nv_e} := by revert hinv hg; simp only [decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, and_assoc, and_imp]; intros; omega)')
                        lines.append(f'{p_ind}  try simp only [hnn_{nv_i}, ↓reduceIte, Option.bind, Bind.bind]')
                interleave_arms = [
                    f'rw [fsaSliceSub_of_le _ _ _ _ (by first | omega | (simp only [{byte_slice_len_rws}, byteSlice, List.length_take, List.length_drop, {to_nat_lit_rws}]; omega))]',
                    f'rw [fsaAssignBvar_of_le _ _ _ (by simp only [{byte_slice_len_rws}, fsaSliceSub_len_le_count, byteSlice, List.length_take, List.length_drop, List.length_nil, {to_nat_lit_rws}]; omega)]',
                ]
                if has_arm:
                    interleave_arms.append('rw [fsaArmTimerVal_ok _ _ _ _ (by omega) hsum_ok]')
                lines.append(f'{p_ind}  try (simp only [fsaAssignBvar_nil, fsaAssignBvar_nil_ok])')
                lines.append(f'{p_ind}  repeat (first | ' + ' | '.join(interleave_arms) + ')')
                rel_leaves = (
                    [f'exact hsv_{ci}.1' for ci in range(num_svars)]
                    + [f'exact hsv_{ci}.2' for ci in range(num_svars)]
                    + [f'exact hbv_{ci}.1' for ci in range(num_bvars)]
                    + [f'exact hbv_{ci}.2' for ci in range(num_bvars)]
                    + [f'(rw [← hsv_{ci}.1]; exact hsv_{ci}.2)' for ci in range(num_svars)]
                    + [f'(rw [← hbv_{ci}.1]; exact hbv_{ci}.2)' for ci in range(num_bvars)]
                )
                # Chain timer relation sequentially through every cancel_timer / arm_timer in the action
                tmr_term = 'hrel_b'
                for s_ast in acts_ast:
                    if s_ast['kind'] == 'cancel_timer' and isinstance(s_ast.get('timer'), int):
                        ti_a = s_ast['timer']
                        tmr_term = f'(rel_cancel_timer _ _ {ti_a} {tmr_term} (by decide))'
                    elif s_ast['kind'] == 'arm_timer' and isinstance(s_ast.get('timer'), int) and s_ast['delay']['kind'] == 'int':
                        ti_a = s_ast['timer']
                        d_a = int(s_ast['delay']['value'])
                        tmr_term = f'(rel_arm_timer _ _ {ti_a} {_lint(d_a)} {tmr_term} (by decide) (by omega) hsum_ok)'
                rel_closer = (
                    f'(try dsimp only); refine ⟨rfl, rfl, hni64, ?_, ?_, ?_, ?_, ?_⟩'
                    f' <;> (try (repeat\' (apply And.intro)))'
                    f' <;> (try dsimp only)'
                    f' <;> first'
                    f' | rfl'
                    f' | (exact {tmr_term}.2.2.2.2.2.1)'
                    f' | (exact {tmr_term}.2.2.2.2.2.2.1)'
                    f' | (exact {tmr_term}.2.2.2.2.2.2.2)'
                    f' | (exact hrel_b.2.2.2.2.2.1)'
                    f' | (exact hrel_b.2.2.2.2.2.2.1)'
                    f' | (exact hrel_b.2.2.2.2.2.2.2)'
                    f' | ' + ' | '.join(rel_leaves) +
                    f' | (simp only [{byte_slice_len_rws}, fsaSliceSub_len_le_count, byteSlice, List.length_take, List.length_drop, List.length_nil, Nat.reduceEqDiff, ↓reduceIte]; omega)'
                    f' | (unfold inI64 Int64Min Int64Max at *; omega)'
                    f' | (try simp only [hargs]; try simp only [inI64, Int64Min, Int64Max] at *; omega)'
                    f' | assumption'
                )
                if has_cap:
                    cat_len_pf = (
                        f'(by simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons, List.length_nil, apply_ite List.length, {byte_slice_len_rws}, fsaSliceSub_len_le_count, byteSlice, List.length_take, List.length_drop, fsaByteExtract, {to_nat_lit_rws}]; first | omega | (split <;> omega))'
                    )
                    lines.append(f'{p_ind}  repeat (first | (simp only [fsaAssignBvar_nil, fsaAssignBvar_nil_ok, Option.bind, Bind.bind, bind_ite_option, ite_some_eq, ite_pair_eq, ite_self, ite_bne_zero_one_zero, ite_beq_zero_one_zero, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]) | (rw [fsaConcatv_ok _ _ {cat_len_pf}]) | (rw [fsaConcatv_zero_ok _ _ {cat_len_pf}]))')
                    if check_invs:
                        lines.append(f'{p_ind}  all_goals (try (have _hev_inv := @evalExtInvs_{tag}_of_ir; dsimp only [cfg_{tag}, cModule_{tag}, emptyEnv] at _hev_inv; rw [_hev_inv _ _ hinv_p (by simp only [Approved.rule_{ri}, setExtSVar, setExtBVar, setExtActive, setExtTimer, setValue, cancelTimer, armTimer{pos_delay_suffix}, ↓reduceIte, Nat.reduceEqDiff]; {rel_closer})]; dsimp only))')
                        lines.append(f'{p_ind}  all_goals (try simp only [Bool.true_eq_false, FSA_OK, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])')
                    lines.append(f'{p_ind}  try (split)')
                    for nv_i in range(len(nonneg_var_exprs)):
                        lines.append(f'{p_ind}  all_goals (try simp only [hnn_{nv_i}, ↓reduceIte, Option.bind, Bind.bind])')
                    lines.append(f'{p_ind}  all_goals (repeat (first | (simp only [fsaAssignBvar_nil, fsaAssignBvar_nil_ok, Option.bind, Bind.bind, bind_ite_option, ite_some_eq, ite_pair_eq, ite_self, ite_bne_zero_one_zero, ite_beq_zero_one_zero, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]) | (rw [fsaConcatv_ok _ _ {cat_len_pf}]) | (rw [fsaConcatv_zero_ok _ _ {cat_len_pf}])))')
                else:
                    lines.append(f'{p_ind}  all_goals (try (dsimp only [Option.bind, Bind.bind]))')
                    if check_invs:
                        lines.append(f'{p_ind}  all_goals (try (have _hev_inv := @evalExtInvs_{tag}_of_ir; dsimp only [cfg_{tag}, cModule_{tag}, emptyEnv] at _hev_inv; rw [_hev_inv _ _ hinv_p (by simp only [Approved.rule_{ri}, setExtSVar, setExtBVar, setExtActive, setExtTimer, setValue, cancelTimer, armTimer{pos_delay_suffix}, ↓reduceIte, Nat.reduceEqDiff]; {rel_closer})]; dsimp only))')
                        lines.append(f'{p_ind}  all_goals (try simp only [Bool.true_eq_false, FSA_OK, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])')
                lines.append(f'{p_ind}  all_goals (try simp only [FSA_OK, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])')
                if check_invs:
                    lines.append(f'{p_ind}  all_goals (try (have _hev_inv := @evalExtInvs_{tag}_of_ir; dsimp only [FSA_OK, cfg_{tag}, cModule_{tag}, emptyEnv] at _hev_inv; rw [_hev_inv _ _ hinv_p (by simp only [Approved.rule_{ri}, setExtSVar, setExtBVar, setExtActive, setExtTimer, setValue, cancelTimer, armTimer{pos_delay_suffix}, ↓reduceIte, Nat.reduceEqDiff]; {rel_closer})]; dsimp only))')
                    lines.append(f'{p_ind}  all_goals (try simp only [Bool.true_eq_false, FSA_OK, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])')
                if lit_rws:
                    lines.append(f'{p_ind}  all_goals (try simp only [{lit_rws}])')
                lines.append(f'{p_ind}  all_goals (repeat (first | rw [fsaByteExtract_eq_byteMod _ 8 (by omega)] | rw [fsaByteExtract_eq_byteMod _ 0 (by omega)]))')
                lines.append(f'{p_ind}  all_goals (try simp only [fsaAssignBvar_nil, fsaAssignBvar_nil_ok])')
                lines.append(f'{p_ind}  all_goals (repeat (first | rw [fsaAssignBvar_of_le _ _ _ (by simp only [{byte_slice_len_rws}, fsaSliceSub_len_le_count, byteSlice, List.length_take, List.length_drop, List.length_nil, {to_nat_lit_rws}]; omega)] | rw [fsaAssignBvar_zero_of_le _ _ _ (by simp only [{byte_slice_len_rws}, fsaSliceSub_len_le_count, byteSlice, List.length_take, List.length_drop, List.length_nil, {to_nat_lit_rws}]; omega)] | rw [fsaSliceSub_of_le _ _ _ _ (by first | omega | (simp only [{byte_slice_len_rws}, byteSlice, List.length_take, List.length_drop, {to_nat_lit_rws}]; omega))]))')
                lines.append(f'{p_ind}  all_goals (try simp only [FSA_OK, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])')
                _emit_field_closer = (
                    f'(try simp only [List.nil_append, List.append_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons, List.map_nil, fieldMatchesIR]); '
                    f'(try dsimp only [TypedIR.eval, TypedIR.getValue, Value]); '
                    f'(try simp only [hargs]); '
                    f'(try rename_i _hd; simp only [decide_eq_true_eq, decide_eq_false_iff_not, Decidable.not_not, Int.not_le] at _hd); '
                    f'(try simp [fieldMatchesIR, TypedIR.eval, TypedIR.getValue, byteSlice, ValueOps.pack16, ValueOps.byteMod, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.replicate, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, Decidable.not_not, Int.not_le, Bool.not_eq_true\', Bool.not_eq_false{val_eq_suffix}]); '
                    f'(try simp only [hargs]); '
                    f'(try simp [*, decide_eq_true_eq, decide_eq_false_iff_not, Int.not_le, Int.not_lt, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.replicate, ↓reduceIte]); '
                    f'(try (have _hnp := Int.not_le.mpr _hd; simp [_hnp, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.replicate, ↓reduceIte])); '
                    f'(try simp [decide_eq_true_eq, decide_eq_false_iff_not, Int.not_le, Int.not_lt]); '
                    f'(try exact decide_eq_true (by omega)); (try rfl); (try exact _hd); (try omega)'
                )
                _max_ef = max((len(mv.get('fields', {})) for mv in model.get('messages', {}).values()), default=1)
                _ef_disj = ' ∨ '.join(f'idx = {k}' for k in range(_max_ef))
                _ef_rcases = ' | '.join('rfl' for _ in range(_max_ef))
                lines.append(f'{p_ind}  all_goals (refine ⟨_, _, rfl, (by simp only [Approved.rule_{ri}, setExtSVar, setExtBVar, setExtActive, setExtTimer, setValue, cancelTimer, armTimer{pos_delay_suffix}, ↓reduceIte, Nat.reduceEqDiff]; {rel_closer}), (by first | exact emitsMatchIR_nil | (apply emitsMatchIR_singleton; refine ⟨rfl, rfl, fun idx hidx => ?_⟩; dsimp only at hidx ⊢; simp only [List.length_cons, List.length_nil] at hidx; have _h_ef : {_ef_disj} := (by omega); (rcases _h_ef with {_ef_rcases}); all_goals (first | omega | (simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons, List.map_nil]; {_emit_field_closer}))))⟩)')
                lines.append(f'{p_ind}rcases hact_ok with ⟨c\', emits, hc_ok, hrel\', hem\'⟩')
                if has_arm:
                    lines.append(f'{p_ind}exact Or.inl ⟨c\', emits, _, hc_ok, ht_ok, hrel\', hem\', hsn⟩')
                else:
                    lines.append(f'{p_ind}exact ⟨c\', emits, _, hc_ok, ht_ok, hrel\', hem\', hsn⟩')

            if has_arm:
                d0 = arm_delays[0]
                lines.append(f'{ind}by_cases hsum_ok : inI64 (nowMs + {_lint(d0)})')
                lines.append(f'{ind}·')
                _emit_ok_body(ind + '  ')
                lines.append(f'{ind}· right')
                lines.append(f'{ind}  unfold evalExtRunAction; dsimp only [cModule_{tag}, List.getElem?_cons_zero, List.getElem?_cons_succ]')
                lines.append(f'{ind}  simp only [evalExtStmts, evalExtFields, evalExtI, evalExtB, evalExtBList, evalExtPackList, setLocInt, setLocBytes, setExtSVar, setExtBVar, setExtActive, setExtTimer, argsToEnv, emptyEnv, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_eq_getElem?_getD, Option.getD_some, Nat.reduceEqDiff, Nat.reduceLeDiff, Option.bind, Bind.bind, bind_ite_option, ite_some_eq, ite_pair_eq, ite_bne_zero_one_zero, ite_beq_zero_one_zero, Bool.not_eq_true\', cfg_{tag}, ↓reduceIte, ne_eq, not_true_eq_false, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true{val_eq_suffix}]')
                lines.append(f'{ind}  try simp only [hargs]')
                _emit_cert_rws(ind + '  ')
                lines.append(f'{ind}  repeat (first | rw [fsaSliceSub_of_le _ _ _ _ (by omega)] | rw [fsaAssignBvar_of_le _ _ _ (by simp only [{byte_slice_len_rws}, fsaSliceSub_len_le_count, byteSlice, List.length_take, List.length_drop, List.length_nil]; omega)])')
                ov_bconsts: list[int] = []
                def _walk_ov_bc(x: Any) -> None:
                    if isinstance(x, dict):
                        if x.get('kind') == 'byte_const' and isinstance(x.get('value'), int):
                            v = x['value']
                            if 0 <= v < 256 and v not in ov_bconsts:
                                ov_bconsts.append(v)
                        for vv in x.values():
                            _walk_ov_bc(vv)
                    elif isinstance(x, list):
                        for vv in x:
                            _walk_ov_bc(vv)
                _walk_ov_bc(acts_ast)
                for et_d in pb_m.get('etmpls', {}).values():
                    _walk_ov_bc(et_d)
                ov_nonneg_rws = ', '.join(f'show (0 : Int) ≤ {v} by decide' for v in sorted(ov_bconsts))
                if ov_nonneg_rws:
                    lines.append(f'{ind}  try simp only [{ov_nonneg_rws}, ↓reduceIte, Option.bind, Bind.bind]')
                for nv_i, nv_e in enumerate([f'(s.values.integers {gi})' for gi in svar_ir_slots] + ([f'v{fi}' for fi, fk in enumerate(ev_kinds[ei]) if fk == 0] if not is_tmr else [])):
                    lines.append(f'{ind}  try ((have hnn_{nv_i} : (0 : Int) ≤ {nv_e} := by revert hinv hg; simp only [decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Bool.and_eq_true, Bool.not_eq_true\', Int.ofNat_eq_natCast, and_assoc, and_imp]; intros; omega); simp only [hnn_{nv_i}, ↓reduceIte, Option.bind, Bind.bind])')
                lines.append(f'{ind}  rw [fsaArmTimerVal_overflow _ _ _ _ (by omega) hni64 (by unfold inI64 Int64Min Int64Max; omega) hsum_ok]')
                ov_to_nat_lits = ', '.join(f'show Int.toNat {n} = {n} from rfl' for n in sorted(set(bvar_caps + [0])))
                byte_cap_int = int(pb_m.get('byte_cap', model.get('byte_cap', 1536)))
                ov_bv_not_gt = ', '.join(
                    f'show ¬ (List.length (s.values.buffers {gi}) > {byte_cap_int}) by omega'
                    for gi in bvar_ir_slots
                )
                lines.append(f'{ind}  try simp only [fsaSliceSub_snd_eq, FSA_OK, FSA_ERR_OVERFLOW, {byte_slice_len_rws}, fsaSliceSub_len_le_count, byteSlice, List.length_take, List.length_drop, {ov_to_nat_lits}, {ov_bv_not_gt + ", " if ov_bv_not_gt else ""}ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]')
                lines.append(f'{ind}  repeat (first | rw [fsaSliceSub_snd_of_le _ _ _ _ _ (by simp only [{byte_slice_len_rws}, byteSlice, List.length_take, List.length_drop, {ov_to_nat_lits}]; omega)] | rw [fsaConcatv_err_prop _ _ FSA_ERR_OVERFLOW (by decide)])')
                lines.append(f'{ind}  try simp only [fsaAssignBvar, FSA_OK, FSA_ERR_OVERFLOW, ne_eq, not_false_eq_true, ↓reduceIte, Option.bind, Bind.bind, bind_ite_option, ite_some_eq, ite_pair_eq, ite_bne_zero_one_zero, ite_beq_zero_one_zero, beq_iff_eq, bne_iff_ne, show ¬ ((1 : Int) = 0) by decide, show ((1 : Int) != 0) = true by decide]')
                lines.append(f'{ind}  try (split)')
                lines.append(f'{ind}  all_goals (try simp only [fsaSliceSub_snd_eq, fsaConcatv_err_one, fsaConcatv_err_prop _ _ FSA_ERR_OVERFLOW (by decide), ite_self, FSA_OK, FSA_ERR_OVERFLOW, {byte_slice_len_rws}, fsaSliceSub_len_le_count, byteSlice, List.length_take, List.length_drop, {ov_to_nat_lits}, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte])')
                if ov_bv_not_gt:
                    lines.append(f'{ind}  all_goals (try simp only [{ov_bv_not_gt}, ↓reduceIte])')
                lines.append(f'{ind}  all_goals (try simp only [fsaConcatv_err_prop _ _ FSA_ERR_OVERFLOW (by decide), fsaAssignBvar, FSA_OK, FSA_ERR_OVERFLOW, ne_eq, not_false_eq_true, ↓reduceIte, Option.bind, Bind.bind, beq_iff_eq, bne_iff_ne, show ¬ ((1 : Int) = 0) by decide, show ((1 : Int) != 0) = true by decide])')
                lines.append(f'{ind}  all_goals (repeat (first | rw [fsaSliceSub_snd_of_le _ _ _ _ _ (by simp only [{byte_slice_len_rws}, byteSlice, List.length_take, List.length_drop, {ov_to_nat_lits}]; omega)] | rw [fsaConcatv_err_prop _ _ FSA_ERR_OVERFLOW (by decide)]))')
                lines.append(f'{ind}  all_goals exact ⟨_, rfl⟩')
            else:
                _emit_ok_body(ind)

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
            env_e = 'emptyEnv' if is_tmr else '(argsToEnv args)'
            fields_e = 'zeroValues' if is_tmr else 'fields'
            firing_e = f'(some {ti_val})' if is_tmr else 'none'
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
            # Emit guard_eq_ir bindings for each distinct rule in rlist
            for pos, r in enumerate(rlist):
                gi = rule_gidx_m[r]
                g_is_tmr = any(event_names.index(rules[rk]['event']) in timer_event_to_ti for rk in range(len(rules)) if rule_gidx_m[rk] == gi)
                g_call = (
                    f'guard_{gi}_eq_ir_{tag} c s nowMs {env_e} {fields_e} hrel'
                    if g_is_tmr else
                    f'guard_{gi}_eq_ir_{tag} c s nowMs args fields hrel hargs'
                )
                out_b.append(f'{ind_b}have hgr_{pos} : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {r} 0) = some (TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{r}.guard, FSA_OK) := by')
                out_b.append(f'{ind_b}  rw [show cModule_{tag}.ruleGidx.getD {r} 0 = {gi} by decide]; exact {g_call}')

            def _emit_hit(hi_pos: int, p_ind: str) -> None:
                rj = rlist[hi_pos]
                aidx_j = rule_aidx_m[rj]
                to_st_j = rule_to_st_m[rj]
                acts_j = pb_m['run_action']['actions'][aidx_j]
                _, has_arm_j, _ = _action_risks(acts_j, pb_m)
                out_b.append(f'{p_ind}have hge_j : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {rj} 0) = some (true, FSA_OK) := by rw [hgr_{hi_pos}, hg_{hi_pos}]')
                # Prove all OTHER rules in rlist are false (pairwise disjointness!)
                for op in range(len(rlist)):
                    if op == hi_pos:
                        continue
                    ro = rlist[op]
                    r_pair_simp = _scoped_ir_simp([f'rule_{rj}', f'rule_{ro}'])
                    out_b.append(f'{p_ind}have hgf_{op} : TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{ro}.guard = false := by')
                    out_b.append(f'{p_ind}  apply Bool.eq_false_iff.mpr; intro hcontra')
                    if hinv_extract_ok:
                        out_b.append(f'{p_ind}  have hinv_d := hinv_to_facts s hadm.valid')
                    else:
                        out_b.append(f'{p_ind}  have hinv_d := hadm.valid')
                    out_b.append(f'{p_ind}  simp only [Approved.rule_{rj}, Approved.rule_{ro}, {r_pair_simp}TypedMachine.eval, TypedMachine.context, TypedIR.eval, TypedIR.getValue, Value, equalValue_int_eq, equalValue_oct_eq, Bool.and_eq_true, Bool.not_eq_true\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le] at hg_{hi_pos} hcontra')
                    if not is_tmr and ev_kinds[ei]:
                        out_b.append(f'{p_ind}  simp only [argsMatchesIR] at hargs')
                        out_b.extend(_unpack_args_lines(p_ind + '  ', ev_kinds[ei], prefix='dv', bprefix='db'))
                        d_ind = p_ind + '  ' + '    ' * len(ev_kinds[ei]) + '  '
                        out_b.append(f'{d_ind}try simp only [hargs] at hg_{hi_pos} hcontra')
                        out_b.append(f'{d_ind}try simp only [Bool.and_eq_true, Bool.not_eq_true\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast] at hg_{hi_pos} hcontra hinv_d')
                        out_b.append(f'{d_ind}first | (simp_all; try omega) | omega')
                    else:
                        out_b.append(f'{p_ind}  try simp only [Bool.and_eq_true, Bool.not_eq_true\', decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le, Int.ofNat_eq_natCast] at hg_{hi_pos} hcontra hinv_d')
                        out_b.append(f'{p_ind}  first | (simp_all; try omega) | omega')
                    out_b.append(f'{p_ind}have hge_f_{op} : evalExtGuard cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK (cModule_{tag}.ruleGidx.getD {ro} 0) = some (false, FSA_OK) := by rw [hgr_{op}, hgf_{op}]')
                # Rewrite evalExtBucketAux to hit rule rj
                out_b.append(f'{p_ind}have hbkt_eq : evalExtBucketAux cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} {env_e} FSA_OK {rlist_lean} (-1) 0 = some (Int.ofNat {rj}, {1 if check_conf_m else 0}, FSA_OK) := by')
                if check_conf_m:
                    for op in range(len(rlist)):
                        if op < hi_pos:
                            out_b.append(f'{p_ind}  rw [evalExtBucketAux_cons_miss _ _ _ _ _ _ _ _ hge_f_{op}]')
                        elif op == hi_pos:
                            out_b.append(f'{p_ind}  rw [evalExtBucketAux_cons_hit_strict _ _ _ _ _ _ _ _ hcc hge_j]')
                        else:
                            out_b.append(f'{p_ind}  rw [evalExtBucketAux_cons_miss _ _ _ _ _ _ _ _ hge_f_{op}]')
                    out_b.append(f'{p_ind}  rfl')
                else:
                    for op in range(hi_pos):
                        out_b.append(f'{p_ind}  rw [evalExtBucketAux_cons_miss _ _ _ _ _ _ _ _ hge_f_{op}]')
                    out_b.append(f'{p_ind}  rw [evalExtBucketAux_cons_hit_fast _ _ _ _ _ _ _ _ hcc hge_j]')
                # Compute `enabled` = `[Approved.rule_rj]`
                ev_nat = ev_int.replace('Int.ofNat ', '')
                out_b.append(f'{p_ind}have hen_eq : enabled Approved.model {{ s with now := nowMs }} {ev_nat} {fields_e} = [Approved.rule_{rj}] := by')
                out_b.append(f'{p_ind}  have _hg_{hi_pos} := hg_{hi_pos}; rw [hst] at _hg_{hi_pos}; simp only [Approved.rule_{rj}] at _hg_{hi_pos}')
                for op in range(len(rlist)):
                    if op != hi_pos:
                        out_b.append(f'{p_ind}  have _hgf_{op} := hgf_{op}; rw [hst] at _hgf_{op}; simp only [Approved.rule_{rlist[op]}] at _hgf_{op}')
                out_b.append(f'{p_ind}  unfold enabled')
                out_b.append(f'{p_ind}  simp only [Approved.model, List.filter_cons, List.filter_nil, {all_rules_csv}, hst, beq_iff_eq, Nat.beq_eq, beq_self_eq_true, Bool.true_and, Bool.false_and, Nat.reduceEqDiff, decide_true, decide_false, ↓reduceIte, _hg_{hi_pos}' + ''.join(f', _hgf_{op}' for op in range(len(rlist)) if op != hi_pos) + ']')
                out_b.append(f'{p_ind}  try simp')
                # Apply rule_{rj}_refines_{tag}
                r_call = f'rule_{rj}_refines_{tag} c s nowMs ' + ('' if is_tmr else 'args fields ') + 'hrel hadm hst hni64 ' + ('' if is_tmr else 'hargs ') + f'hg_{hi_pos}'
                exp_simp = f'show ({exp_int} : Int) ≥ 0 by decide, show cModule_{tag}.expiringCancelsActive = true from rfl, show ({exp_int} : Int).toNat = {ti_val} from rfl' if is_tmr else f'show ¬(({exp_int} : Int) ≥ 0) by decide'
                if has_arm_j:
                    out_b.append(f'{p_ind}rcases {r_call} with ⟨c\', emits, t, hact, hrr, hr\', hem\', hnow\'⟩ | ⟨c\', hact⟩')
                    out_b.append(f'{p_ind}· left')
                    out_b.append(f'{p_ind}  have hft : fire Approved.model {{ s with now := nowMs }} {ev_nat} {fields_e} {firing_e} = .ok t := by unfold fire; rw [hen_eq]; exact hrr')
                    out_b.append(f'{p_ind}  refine ⟨c\', emits, Int.ofNat {rj}, t, ?_, hft, hr\', admitted_of_fire_ok_parts {{ s with now := nowMs }} _ {fields_e} {firing_e} t hadm.state hadm.timers hwt hft, hem\', hnow\'⟩')
                    out_b.append(f'{p_ind}  unfold evalExtFireTimed; simp only [hst_lt, hev_ge, hev_lt, hbid, hbid_ge, hrlist, and_self, ↓reduceIte, bind, Option.bind_some]; rw [hbkt_eq]; simp only [hcc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some, show ((Int.ofNat {rj}) < 0) = False by decide, show (Int.ofNat {rj}).toNat = {rj} from rfl, show cModule_{tag}.ruleAidx.getD {rj} 0 = {aidx_j} by decide, show cModule_{tag}.ruleToState.getD {rj} 0 = {to_st_j} by decide, {exp_simp}, decide_true, decide_false, Bool.true_and, Bool.false_and]; rw [hact]; rfl')
                    out_b.append(f'{p_ind}· right; right')
                    out_b.append(f'{p_ind}  refine ⟨c\', Int.ofNat {rj}, ?_⟩')
                    out_b.append(f'{p_ind}  unfold evalExtFireTimed; simp only [hst_lt, hev_ge, hev_lt, hbid, hbid_ge, hrlist, and_self, ↓reduceIte, bind, Option.bind_some]; rw [hbkt_eq]; simp only [hcc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some, show ((Int.ofNat {rj}) < 0) = False by decide, show (Int.ofNat {rj}).toNat = {rj} from rfl, show cModule_{tag}.ruleAidx.getD {rj} 0 = {aidx_j} by decide, show cModule_{tag}.ruleToState.getD {rj} 0 = {to_st_j} by decide, {exp_simp}, decide_true, decide_false, Bool.true_and, Bool.false_and]; rw [hact]; rfl')
                else:
                    out_b.append(f'{p_ind}rcases {r_call} with ⟨c\', emits, t, hact, hrr, hr\', hem\', hnow\'⟩')
                    out_b.append(f'{p_ind}left')
                    out_b.append(f'{p_ind}have hft : fire Approved.model {{ s with now := nowMs }} {ev_nat} {fields_e} {firing_e} = .ok t := by unfold fire; rw [hen_eq]; exact hrr')
                    out_b.append(f'{p_ind}refine ⟨c\', emits, Int.ofNat {rj}, t, ?_, hft, hr\', admitted_of_fire_ok_parts {{ s with now := nowMs }} _ {fields_e} {firing_e} t hadm.state hadm.timers hwt hft, hem\', hnow\'⟩')
                    out_b.append(f'{p_ind}unfold evalExtFireTimed; simp only [hst_lt, hev_ge, hev_lt, hbid, hbid_ge, hrlist, and_self, ↓reduceIte, bind, Option.bind_some]; rw [hbkt_eq]; simp only [hcc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some, show ((Int.ofNat {rj}) < 0) = False by decide, show (Int.ofNat {rj}).toNat = {rj} from rfl, show cModule_{tag}.ruleAidx.getD {rj} 0 = {aidx_j} by decide, show cModule_{tag}.ruleToState.getD {rj} 0 = {to_st_j} by decide, {exp_simp}, decide_true, decide_false, Bool.true_and, Bool.false_and]; rw [hact]; rfl')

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
                out_b.append(f'{p_ind}by_cases hg_{pos} : TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{rp}.guard = true')
                out_b.append(f'{p_ind}·')
                _emit_hit(pos, p_ind + '  ')
                out_b.append(f'{p_ind}· have hg_f_{pos} : TypedMachine.eval {{ s with now := nowMs }} {fields_e} Approved.rule_{rp}.guard = false := Bool.eq_false_iff.mpr hg_{pos}')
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
            f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} (argsToEnv args) (Int.ofNat ev) (-1) FSA_OK = some (false, c\', [], ruleIdx, FSA_ERR_OVERFLOW)) := by',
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
            f'theorem {t_ftmr} (c : CExtMachine) (s : Snapshot) (nowMs : Int) (ti : Nat)',
            f'    (hrel : ExtTimedStateRelM c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 nowMs)',
            f'    (hwt : FormalSpecAgent.TimerRank.WellTimed (cancelTimer {{ s with now := nowMs }} ti))',
            f'    (hti : ti < {num_timers}) :',
            f'    (∃ c\' emits ruleIdx t,',
            f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} emptyEnv (Int.ofNat (Approved.model.timerEvents ti)) (Int.ofNat ti) FSA_OK = some (true, c\', emits, ruleIdx, FSA_OK) ∧',
            f'      fire Approved.model {{ s with now := nowMs }} (Approved.model.timerEvents ti) zeroValues (some ti) = .ok t ∧',
            f'      ExtTimedStateRelM c\' t.after ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers t.after ∧',
            f'      emitsMatchIR emits t.emitted ∧ t.after.now = nowMs) ∨',
            f'    (∃ ruleIdx,',
            f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} emptyEnv (Int.ofNat (Approved.model.timerEvents ti)) (Int.ofNat ti) FSA_OK = some (false, {{ c with nowMs := nowMs }}, [], ruleIdx, FSA_ERR_UNCOVERED) ∧',
            f'      fire Approved.model {{ s with now := nowMs }} (Approved.model.timerEvents ti) zeroValues (some ti) = .error .uncovered) ∨',
            f'    (∃ c\' ruleIdx,',
            f'      evalExtFireTimed cfg_{tag} cModule_{tag} {{ c with nowMs := nowMs }} emptyEnv (Int.ofNat (Approved.model.timerEvents ti)) (Int.ofNat ti) FSA_OK = some (false, c\', [], ruleIdx, FSA_ERR_OVERFLOW)) := by',
            f'  have hst_mem := hadm.state',
            f'  simp only [Approved.declaredStates, List.mem_cons, List.not_mem_nil, or_false] at hst_mem',
            f'  have hti_c : ' + ' ∨ '.join(f'ti = {k}' for k in range(num_timers)) + ' := by omega',
            f'  rcases hst_mem with ' + ' | '.join('hst' for _ in range(num_states)),
        ])
        for si in range(num_states):
            lines.append(f'  · rcases hti_c with ' + ' | '.join('rfl' for _ in range(num_timers)))
            for ti_k in range(num_timers):
                ei_t = timer_events[ti_k]
                lines.append(f'    · have htev_k : Approved.model.timerEvents {ti_k} = {ei_t} := rfl')
                lines.append(f'      rw [htev_k]')
                lines.extend(_emit_bucket_proof('      ', si, ei_t, True, ti_k))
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
            f'      evalExtAdvanceOne cfg_{tag} cModule_{tag} c atMs = some (-1, c\', [], ruleIdx, FSA_ERR_OVERFLOW)) := by',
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
            f'    have hnotneg : ¬ (Int.ofNat te.timer < 0) := by change ¬((te.timer : Int) < 0); omega',
            f'    have htoNat : (Int.ofNat te.timer).toNat = te.timer := rfl',
            f'    by_cases hdue : te.due ≤ atMs',
            f'    · have hnotgt : ¬ c.due te.timer > atMs := by rw [hpick.2]; omega',
            f'      have htev_eq : cModule_{tag}.timerEvents.getD te.timer 0 = Approved.model.timerEvents te.timer := {t_tev} te.timer hti_lt',
            f'      have hge_now : s.now ≤ te.due := (FormalSpecAgent.TimerRank.wellTimed_iff s).mp hadm.timed te hmem',
            f'      have hwt_c : FormalSpecAgent.TimerRank.WellTimed (cancelTimer {{ s with now := te.due }} te.timer) := by',
            f'        apply (FormalSpecAgent.TimerRank.wellTimed_iff _).mpr',
            f'        intro e he; rcases hopt e (List.mem_filter.mp he).1 with h | ⟨h, _⟩ <;> (dsimp only [cancelTimer]; omega)',
            f'      rcases {t_ftmr} c s te.due te.timer hrel hadm (hpick.2 ▸ hte_r.2.2.2) hwt_c hti_lt with ⟨c\', emits, ruleIdx, t, hf_c, hf_ir, hr\', ha\', hem\', hnow\'⟩ | ⟨ruleIdx, hf_c, hf_ir⟩ | ⟨c\', ruleIdx, hf_c⟩',
            f'      · right; right; left',
            f'        refine ⟨te, c\', emits, ruleIdx, t, rfl, hdue, ?_, ?_, hr\', ha\', hem\', hnow\'⟩',
            f'        · unfold evalExtAdvanceOne; simp only [hnotlt, hpick.1, hdue_s, htoNat, hnotgt, hnotneg, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, htev_eq, hpick.2, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, hdue]',
            f'        · unfold stepTimer; simp [show ¬ te.due < s.now by omega, hn, hf_ir]',
            f'      · right; right; right; left',
            f'        refine ⟨te, ruleIdx, rfl, hdue, ?_, ?_⟩',
            f'        · unfold evalExtAdvanceOne; simp only [hnotlt, hpick.1, hdue_s, htoNat, hnotgt, hnotneg, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, htev_eq, hpick.2, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, FSA_ERR_UNCOVERED, hdue]',
            f'        · unfold stepTimer; simp [show ¬ te.due < s.now by omega, hn, hf_ir]',
            f'      · right; right; right; right',
            f'        refine ⟨te, c\', ruleIdx, rfl, hdue, ?_⟩',
            f'        unfold evalExtAdvanceOne; simp only [hnotlt, hpick.1, hdue_s, htoNat, hnotgt, hnotneg, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, htev_eq, hpick.2, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, FSA_ERR_OVERFLOW, hdue]',
            f'    · right; left',
            f'      have hgt : c.due te.timer > atMs := by rw [hpick.2]; omega',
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
            f'      evalExtTickOneWsTimed cfg_{tag} cModule_{tag} c upToMs = some (-FSA_ERR_OVERFLOW, {"c" if atomic_rb_m else "c\'"}, [], ruleIdx)) := by',
            f'  rcases {t_aone} c s upToMs hrel hadm hni64 hle with H | H | H | ⟨te, r, hn, hd, ha, hs⟩ | ⟨te, c\', r, hn, hd, ha⟩',
            f'  · left; rcases H with ⟨h1, h2, h3⟩; exact ⟨h1, by unfold evalExtTickOneWsTimed; simp [h2], h3⟩',
            f'  · right; left; rcases H with ⟨te, h1, h2, h3, h4⟩; exact ⟨te, h1, h2, by unfold evalExtTickOneWsTimed; simp [h3], h4⟩',
            f'  · right; right; left; rcases H with ⟨te, c\', em, r, t, h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨te, c\', em, r, t, h1, h2, by unfold evalExtTickOneWsTimed; simp [h3], h4, h5, h6, h7, h8⟩',
            f'  · right; right; right; left; exact ⟨te, r, hn, hd, by unfold evalExtTickOneWsTimed; simp [ha, show cfg_{tag}.atomicRollback = {hrb_val} from rfl, FSA_ERR_UNCOVERED, FSA_OK], hs⟩',
            f'  · right; right; right; right; exact ⟨te, c\', r, hn, hd, by unfold evalExtTickOneWsTimed; simp [ha, show cfg_{tag}.atomicRollback = {hrb_val} from rfl, FSA_ERR_OVERFLOW, FSA_OK]⟩',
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
            f'      (err = FSA_ERR_TIMER_STEPS ∨ err = FSA_ERR_UNCOVERED ∨ err = FSA_ERR_OVERFLOW)) := by',
            f'  induction fuel generalizing c s cEm iEm with',
            f'  | zero =>',
            f'    have hnd := {t_ndue} c s hrel',
            f'    cases hn : nextTimer s with',
            f'    | none =>',
            f'      rw [hn] at hnd',
            f'      left',
            f'      have hnil := nextTimer_none_imp_nil s hn',
            f'      refine ⟨{{ c with nowMs := atMs }}, {{ after := {{ s with now := atMs }}, trace := [] }}, cEm, ?_, ?_, rel_set_now c s atMs hrel hni64, ?_, rfl, by intro te hte; simp [hnil] at hte, by simpa using hem⟩',
            f'      · rcases {t_aone} c s atMs hrel hadm hni64 hle with ⟨_, ha1, _⟩ | ⟨_, hne, _⟩ | ⟨_, _, _, _, _, hne, _⟩ | ⟨_, _, hne, _⟩ | ⟨_, _, _, hne, _⟩',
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
            f'        · rcases {t_aone} c s atMs hrel hadm hni64 hle with ⟨hne, _⟩ | ⟨_, _, _, ha1, _⟩ | ⟨_, _, _, _, _, hne, hd, _⟩ | ⟨_, _, hne, hd, _⟩ | ⟨_, _, _, hne, hd, _⟩',
            f'          · rw [hn] at hne; cases hne',
            f'          · simp [evalExtAdvanceAux, hnd, hdue, ha1, FSA_OK]',
            f'          all_goals (rw [hn] at hne; injection hne with heq; subst heq; omega)',
            f'        · rw [BatchMachine.advanceAux.eq_def]; split <;> first | (simp_all; done) | (rename_i hne; simp only [hn, Option.some.injEq] at hne; subst hne; rw [dite_eq_right hdue])',
            f'        · exact ⟨(FormalSpecAgent.TypedFiringContracts.invariants_clock_irrelevant Approved.model s atMs).symm.trans hadm.valid, hadm.state, hadm.timers, by apply (FormalSpecAgent.TimerRank.wellTimed_iff _).mpr; intro e he; exact Int.le_of_lt (hfut e he)⟩',
            f'  | succ k ih =>',
            f'    rcases {t_aone} c s atMs hrel hadm hni64 hle with ⟨hn, ha1, hr\'⟩ | ⟨te, hn, hgt, ha1, hr\'⟩ | ⟨te, c1, em1, r1, t1, hn, hdue, ha1, hs1, hr1, ha_t1, hem1, hnow1⟩ | ⟨te, r1, hn, hdue, ha1, _⟩ | ⟨te, c1, r1, hn, hdue, ha1⟩',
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
            f'    · right; exact ⟨c1, cEm, FSA_ERR_OVERFLOW, by simp [evalExtAdvanceAux, ha1], Or.inr (Or.inr rfl)⟩',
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
            f'      (err = FSA_ERR_TIMER_STEPS ∨ err = FSA_ERR_UNCOVERED ∨ err = FSA_ERR_OVERFLOW)) := by',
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
            f'      (err = FSA_ERR_TIMER_STEPS ∨ err = FSA_ERR_UNCOVERED ∨ err = FSA_ERR_OVERFLOW)) := by',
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
            f'    have hne : (err != FSA_OK) = true := by rcases herr with rfl | rfl | rfl <;> decide',
            f'    have herr_nz : err ≠ 0 := by rcases herr with rfl | rfl | rfl <;> decide',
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
            f'      (err = FSA_ERR_TIMER_STEPS ∨ err = FSA_ERR_UNCOVERED ∨ err = FSA_ERR_OVERFLOW)) := by',
            f'  have hnorm : fsaNormExtEventArgs cModule_{tag} (Int.ofNat ev) args = FSA_OK := by',
            f'    simp only [Approved.model, List.mem_cons, List.not_mem_nil, or_false] at hev',
            f'    rcases hev with ' + ' | '.join('hev_eq' for _ in ext_event_indices),
        ])
        for ei in ext_event_indices:
            lines.append(f'    · subst hev_eq; simp only [argsMatchesIR] at hargs')
            lines.extend(_unpack_args_lines('      ', ev_kinds[ei], prefix='nv', bprefix='nb'))
            n_ind = '      ' + '    ' * len(ev_kinds[ei]) + ('  ' if ev_kinds[ei] else '')
            args_lit = '[' + ', '.join((f'CExtVal.int nv{fi}' if fk == 0 else f'CExtVal.bytes nb{fi}') for fi, fk in enumerate(ev_kinds[ei])) + ']'
            lines.append(f'{n_ind}unfold fsaNormExtEventArgs cModule_{tag}; simp [fsaNormExtEventArgs.chk, FSA_OK, FSA_ERR_BYTE_CAP' + (', ' + ', '.join(f'show ¬ nb{fi}.length > {byte_cap} by simp only [hargs] at *; omega' for fi, fk in enumerate(ev_kinds[ei]) if fk == 3) if any(fk == 3 for fk in ev_kinds[ei]) else '') + ']')
        lines.extend([
            f'  rcases {t_adv} c s nowMs hrel hadm hni64 hnonneg hle with ⟨c1, b1, em1, hadv_c, hadv_ir, hr1, ha1, hn1, hfut1, hem1⟩ | ⟨c1, em1, err, hadv_c, herr⟩',
            f'  · have hwt1 : FormalSpecAgent.TimerRank.WellTimed {{ b1.after with now := nowMs }} := by',
            f'      apply (FormalSpecAgent.TimerRank.wellTimed_iff _).mpr; intro te hte; exact Int.le_of_lt (hfut1 te hte)',
            f'    have hr1_eq : {{ c1 with nowMs := nowMs }} = c1 := by cases c1; dsimp only; congr; exact (hr1.2.1.trans hn1).symm',
            f'    have hs1_eq : {{ b1.after with now := nowMs }} = b1.after := by cases hb : b1.after with | mk v st n tm => simp only [hb] at hn1 ⊢; exact congrArg (fun x => Snapshot.mk v st x tm) hn1.symm',
            f'    rcases {t_fext} c1 b1.after nowMs ev args fields hr1 ha1 hni64 hwt1 hev hargs with ⟨c2, em2, r2, t2, hf_c, hf_ir, hr2, ha2, hem2, hnow2⟩ | ⟨r2, hf_c, hf_ir⟩ | ⟨c2, r2, hf_c⟩',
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
            f'      refine ⟨{"c" if atomic_rb_m else "c2"}, em1, r2, FSA_ERR_OVERFLOW, ?_, Or.inr (Or.inr rfl)⟩',
            f'      unfold evalExtStepWsTimed; rw [hr1_eq] at hf_c',
            f'      have hev_nn : Int.ofNat ev ≥ 0 := by change (ev : Int) ≥ 0; omega',
            f'      simp only [hnorm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]; rw [hadv_c]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev_nn, bind, Option.bind_some]; rw [hf_c]; simp [FSA_OK, FSA_ERR_OVERFLOW, show cfg_{tag}.atomicRollback = {hrb_val} from rfl]',
            f'  · right',
            f'    refine ⟨{"c" if atomic_rb_m else "c1"}, em1, -1, err, ?_, herr⟩',
            f'    have hne : (err != FSA_OK) = true := by rcases herr with rfl | rfl | rfl <;> decide',
            f'    have herr_nz : err ≠ 0 := by rcases herr with rfl | rfl | rfl <;> decide',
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
            f'      (err = FSA_ERR_TIMER_STEPS ∨ err = FSA_ERR_UNCOVERED ∨ err = FSA_ERR_OVERFLOW)) := by',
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
            f'      have hne : ((-err) == FSA_OK) = false := by rcases herr with rfl | rfl | rfl <;> decide',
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
            f'          have := (hrF.2.2.2.2.2.2.1 te hm).2.1; rw [hteq, hAF] at this; cases this',
            f'        · rcases hrF.2.2.2.2.2.2.2 i hi hAF with ⟨te, hm, hteq, _⟩',
            f'          have := (hrS.2.2.2.2.2.2.1 te hm).2.1; rw [hteq, hAS] at this; cases this',
            f'        · rfl',
            f'      · intro hAF',
            f'        rcases hrF.2.2.2.2.2.2.2 i hi hAF with ⟨te, hm, hteq, hdueF, _⟩',
            f'        have hdueS := (hrS.2.2.2.2.2.2.1 te hm).2.2.1',
            f'        rw [hteq] at hdueS; rw [← hdueF, hdueS]',
            f'    · rw [hsS] at h1S; simp only [Option.some.injEq, Prod.mk.injEq] at h1S',
            f'      rcases herrS with rfl | rfl | rfl <;> simp [FSA_OK, FSA_ERR_TIMER_STEPS, FSA_ERR_UNCOVERED, FSA_ERR_OVERFLOW] at h1S',
            f'  · rw [hsF] at h1F; simp only [Option.some.injEq, Prod.mk.injEq] at h1F',
            f'    rcases herrF with rfl | rfl | rfl <;> simp [FSA_OK, FSA_ERR_TIMER_STEPS, FSA_ERR_UNCOVERED, FSA_ERR_OVERFLOW] at h1F',
            '',
        ])
        _add_thm(t_equiv)

    lines.append('end TVProof\n')
    return '\n'.join(lines), theorems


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
        if not parsed_by_mode[mode]['is_ext_timed_subset']:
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
        c_parts.append(_render_timed_c_module_def(tag, parsed_by_mode[mode]))
    c_parts.append('end CArtifact\n')
    (out_dir / 'CArtifact.lean').write_text('\n'.join(c_parts), encoding='utf-8')

    proof_src, theorem_names = _render_timed_lean_proof_file(
        model=model,
        approved_src=approved_src,
        modes=modes,
        parsed_by_mode=parsed_by_mode,
        cert_site_records=cert_site_records,
    )
    _audit_no_sorry(proof_src, 'TVProof.lean')
    (out_dir / 'TVProof.lean').write_text(proof_src, encoding='utf-8')

    audit_src = 'import TVProof\n' + ''.join(f'#print axioms TVProof.{t}\n' for t in theorem_names)
    (out_dir / 'TVAudit.lean').write_text(audit_src, encoding='utf-8')

    env = dict(__import__('os').environ, LEAN_PATH=lean_path_val)
    for mod in modules_to_build:
        proc = subprocess.run(
            [lean_bin, '-o', f'{mod}.olean', f'{mod}.lean'],
            cwd=out_dir, env=env, capture_output=True, text=True, timeout=240, check=False,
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
        'timers_total': parsed_by_mode[ref_mode]['parsed_bodies']['timer_info']['num_timers'],
        'timer_info': parsed_by_mode[ref_mode]['parsed_bodies']['timer_info'],
        'commit_before_emit_verified': bool(parsed_by_mode[ref_mode]['parsed_bodies']['run_action']['commit_before_emit']),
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
        f'- Theorems proved: **{len(theorem_names)}** (zero `sorry`, standard axioms only)',
        f'- Runtime contracts (`contract_dependent`): **{len(TIMED_RUNTIME_CONTRACTS)}**',
    ]
    (out_dir / 'tv-summary.md').write_text('\n'.join(md) + '\n', encoding='utf-8')
    return report
