"""Generic IR-to-C99 Translation Validation checker (`tv-check`, `fsa-tv-check-v1`).

Independently reads actual delivered `.c` / `.h` files via Clang JSON AST
(`tv_c_frontend.py`), reifies the parsed C AST and runtime helper provenance
into a fresh Lean 4.35.0 project alongside existing `FormalSpecAgent` IR
semantics (`lean_timed_contracts.render`), proves initialization, single-step
refinement, failure/rollback behavior, per-`*_cert` path-sensitive no-overflow
obligations, strict-vs-fast observational equivalence, and finite-trace
refinement, and audits zero `sorry` / standard axioms only.

Zero protocol-specific names or rule answers are hardcoded here.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from typing import Any

from protocol_lab.ir import load

from . import lean_timed_contracts
from .lean_timed_check import MODULES as BASE_LEAN_MODULES
from .tv_c_frontend import (
    TCB_AND_ASSUMPTIONS,
    TVFrontendError,
    parse_c_module,
    parse_runtime_subset_defs,
)


SCHEMA = 'fsa-tv-check-v1'
ALLOWED_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
AXIOM_LINE_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$")
NO_AXIOM_LINE_RE = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")
HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE / 'lean'
TV_MODULES = ('TVRuntime', 'TVCore', 'TVExtCore')


class TVCheckError(ValueError):
    """Fail-closed error raised when translation validation rejects an artifact."""


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _lean_int(n: int) -> str:
    return f'({n} : Int)' if n < 0 else str(n)


def _lean_expr(e: dict[str, Any]) -> str:
    k = e['kind']
    if k == 'int':
        return f'CExpr.litInt {_lean_int(e["value"])}'
    if k == 'state_var':
        return f'CExpr.stateVar {e["slot"]}'
    if k == 'unary':
        if e['op'] == 'not':
            return f'CExpr.notE ({_lean_expr(e["arg"])})'
        if e['op'] == 'neg':
            return f'CExpr.negE ({_lean_expr(e["arg"])})'
        raise TVCheckError(f'Unsupported unary op for Lean reification: {e}')
    if k == 'binop':
        op_map = {
            'add': 'addE', 'sub': 'subE', 'eq': 'eqE', 'ne': 'neE',
            'lt': 'ltE', 'le': 'leE', 'gt': 'gtE', 'ge': 'geE',
            'and': 'andE', 'or': 'orE',
        }
        if e['op'] not in op_map:
            raise TVCheckError(f'Unsupported binop for Lean reification: {e}')
        return f'CExpr.{op_map[e["op"]]} ({_lean_expr(e["lhs"])}) ({_lean_expr(e["rhs"])})'
    if k == 'ite':
        return f'CExpr.iteE ({_lean_expr(e["cond"])}) ({_lean_expr(e["then"])}) ({_lean_expr(e["else"])})'
    if k == 'rt_arith':
        op = e['op']
        cert = bool(e.get('certified'))
        if op == 'add':
            ctor = 'rtAddCert' if cert else 'rtAdd'
        elif op == 'sub':
            ctor = 'rtSubCert' if cert else 'rtSub'
        else:
            raise TVCheckError(f'Unsupported rt_arith op for scalar Lean reification: {e}')
        return f'CExpr.{ctor} ({_lean_expr(e["lhs"])}) ({_lean_expr(e["rhs"])})'
    raise TVCheckError(f'Unsupported C AST expression for Lean reification: {e}')


def _lean_assign_list(stmts: list[dict[str, Any]]) -> str:
    items = []
    for s in stmts:
        if s['kind'] != 'set_svar':
            raise TVCheckError(f'Unsupported action assignment in scalar subset: {s}')
        items.append(f'{{ slot := {s["slot"]}, rhs := {_lean_expr(s["value"])} }}')
    return '[' + ', '.join(items) + ']'


def _lean_nat_list(vals: list[int]) -> str:
    return '[' + ', '.join(str(int(v)) for v in vals) + ']'


def _lean_int_list(vals: list[int]) -> str:
    return '[' + ', '.join(_lean_int(int(v)) for v in vals) + ']'


def _lean_int_matrix(rows: list[list[int]]) -> str:
    return '[' + ', '.join(_lean_int_list(r) for r in rows) + ']'


def _collect_state_slots(expr: dict[str, Any], out: set[int]) -> None:
    k = expr.get('kind')
    if k == 'state_var':
        out.add(int(expr['slot']))
    for key in ('arg', 'lhs', 'rhs', 'cond', 'then', 'else'):
        if key in expr and isinstance(expr[key], dict):
            _collect_state_slots(expr[key], out)


def _render_c_module_def(name: str, parsed: dict[str, Any]) -> str:
    macros = parsed['build_config']['macros']
    pfx_u = parsed['module_prefix'].upper()
    num_states = int(macros[f'{pfx_u}_NUM_STATES'])
    num_vars = int(macros[f'{pfx_u}_NUM_SCALAR_VARS'])
    num_events = int(macros[f'{pfx_u}_NUM_EVENTS'])
    num_rules = int(macros[f'{pfx_u}_NUM_RULES'])
    tables = parsed['tables']
    bodies = parsed['parsed_bodies']
    guards_map = bodies['eval_guard']['guards']
    actions_map = bodies['run_action']['actions']
    guards_list = [_lean_expr(guards_map[i]) for i in sorted(guards_map)]
    actions_list = [_lean_assign_list(actions_map[i]) for i in sorted(actions_map)]
    inv_raw = bodies['check_inv_err']
    invs_list = [_lean_expr(inv) for inv in inv_raw] if inv_raw else []
    init_list = _lean_assign_list(bodies['init']['assignments'])
    strict_arith = macros.get('FSA_STRICT') != 'UNDEFINED' and int(macros.get('FSA_STRICT', 0)) != 0
    check_conflicts = int(macros.get(f'{pfx_u}_CHECK_CONFLICTS', 0)) != 0
    atomic_rollback = int(macros.get(f'{pfx_u}_ATOMIC_ROLLBACK', 0)) != 0
    check_invariants = int(macros.get(f'{pfx_u}_CHECK_INVARIANTS', 0)) != 0

    return (
        f'def cfg_{name} : CRuntimeCfg := {{\n'
        f'  strictArith := {"true" if strict_arith else "false"},\n'
        f'  checkConflicts := {"true" if check_conflicts else "false"},\n'
        f'  atomicRollback := {"true" if atomic_rollback else "false"},\n'
        f'  checkInvariants := {"true" if check_invariants else "false"}\n'
        f'}}\n\n'
        f'def cModule_{name} : CModule := {{\n'
        f'  numStates := {num_states},\n'
        f'  numVars := {num_vars},\n'
        f'  numEvents := {num_events},\n'
        f'  numRules := {num_rules},\n'
        f'  eventOrigin := {_lean_int_list(tables["event_origin"])},\n'
        f'  eventNfields := {_lean_int_list(tables["event_nfields"])},\n'
        f'  initAssigns := {init_list},\n'
        f'  invariants := [{", ".join(invs_list)}],\n'
        f'  guards := [{", ".join(guards_list)}],\n'
        f'  actions := [{", ".join(actions_list)}],\n'
        f'  ruleGidx := {_lean_nat_list(tables["rule_gidx"])},\n'
        f'  ruleAidx := {_lean_nat_list(tables["rule_aidx"])},\n'
        f'  ruleToState := {_lean_nat_list(tables["rule_to_state"])},\n'
        f'  bktRules := {_lean_nat_list(tables["bkt_rules"])},\n'
        f'  bktOff := {_lean_nat_list(tables["bkt_off"])},\n'
        f'  bktLen := {_lean_nat_list(tables["bkt_len"])},\n'
        f'  seBkt := {_lean_int_matrix(tables["se_bkt"])}\n'
        f'}}\n'
    )


def _verify_bounds_cert(
    bounds_cert_path: Path,
    model_path: Path,
    model_data: dict[str, Any],
    parsed_fast: dict[str, Any],
    formal_framework_path: Path | None,
    *,
    scalar_only: bool = False,
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Verify `bounds-cert.json` bindings and map every `*_cert` AST call site to certified vars."""
    cert = json.loads(bounds_cert_path.read_text(encoding='utf-8'))
    if cert.get('schema') != 'fsa-lean-bounds-cert-v1':
        raise TVCheckError(f'Invalid bounds-cert schema: {cert.get("schema")}')
    mod_sha = _sha256_file(model_path)
    cert_mods = cert.get('modules', {})
    matched_id = None
    matched_entry = None
    for mid, entry in cert_mods.items():
        if entry.get('model_sha256') == mod_sha:
            matched_id = mid
            matched_entry = entry
            break
    if matched_entry is None:
        raise TVCheckError(
            f'bounds-cert does not contain matching model_sha256 ({mod_sha}) for {model_path.name}'
        )
    if formal_framework_path is not None:
        fw = json.loads(formal_framework_path.read_text(encoding='utf-8'))
        if cert.get('formal_framework_commit') != fw.get('commit'):
            raise TVCheckError(
                f'bounds-cert commit {cert.get("formal_framework_commit")} != formal framework {fw.get("commit")}'
            )
        fw_mod = None
        for fm in fw.get('modules', []):
            if fm['id'].endswith('/' + matched_id) or fm['id'] == matched_id:
                fw_mod = fm
                break
        if fw_mod is None or fw_mod.get('proof_manifest_sha256') != matched_entry.get('proof_manifest_sha256'):
            raise TVCheckError(
                f'bounds-cert proof_manifest_sha256 mismatch for {matched_id}'
            )

    if scalar_only:
        var_names = [
            vn for vn, vdef in model_data.get('variables', {}).items()
            if vdef.get('type') != 'bytes'
        ]
    else:
        var_names = list(model_data.get('variables', {}).keys())
    int_bounds = matched_entry.get('int_bounds', {})
    cert_sites = parsed_fast['parsed_bodies']['run_action']['cert_sites']
    raw_cert_calls = parsed_fast.get('raw_cert_calls', [])
    site_records: list[dict[str, Any]] = []
    for idx, site in enumerate(cert_sites):
        slots: set[int] = set()
        _collect_state_slots(site['lhs'], slots)
        _collect_state_slots(site['rhs'], slots)
        bound_vars = []
        site_line = site.get('line') or (
            raw_cert_calls[idx].get('line') if idx < len(raw_cert_calls) else None
        )
        for sl in sorted(slots):
            if sl >= len(var_names):
                raise TVCheckError(f'cert site {idx} references out-of-range variable slot {sl}')
            vname = var_names[sl]
            binfo = int_bounds.get(vname)
            if not binfo or not binfo.get('elision_safe'):
                raise TVCheckError(
                    f'cert site {idx} (line {site_line}) references uncertified variable {vname!r}'
                )
            if binfo.get('lo') is None or binfo.get('hi') is None:
                raise TVCheckError(f'cert site {idx} variable {vname!r} lacks finite [lo, hi] bounds')
            bound_vars.append({
                'slot': sl,
                'var': vname,
                'lo': int(binfo['lo']),
                'hi': int(binfo['hi']),
                'invariants': list(binfo.get('invariants', [])),
            })
        site_records.append({
            'index': idx,
            'aidx': site['aidx'],
            'stmt_index': site['stmt_index'],
            'target_slot': site['target_slot'],
            'op': site['op'],
            'line': site_line,
            'lhs': site['lhs'],
            'rhs': site['rhs'],
            'certified_vars': bound_vars,
        })
    return {
        'bounds_cert_path': str(bounds_cert_path),
        'bounds_cert_sha256': _sha256_file(bounds_cert_path),
        'matched_module': matched_id,
        'proof_manifest_sha256': matched_entry.get('proof_manifest_sha256'),
    }, site_records


def _render_c_expr_with_cmid(e: dict[str, Any], state_expr: str) -> str:
    """Render a scalar C AST expression as a pure mathematical Lean `Int` over `CMachine`."""
    k = e['kind']
    if k == 'int':
        return _lean_int(e['value'])
    if k == 'state_var':
        return f'({state_expr}).vars {e["slot"]}'
    if k == 'unary':
        if e['op'] == 'neg':
            return f'(-({_render_c_expr_with_cmid(e["arg"], state_expr)}))'
        raise TVCheckError(f'Unsupported unary op in cert site expr: {e}')
    if k == 'binop':
        lhs = _render_c_expr_with_cmid(e['lhs'], state_expr)
        rhs = _render_c_expr_with_cmid(e['rhs'], state_expr)
        if e['op'] == 'add':
            return f'(({lhs}) + ({rhs}))'
        if e['op'] == 'sub':
            return f'(({lhs}) - ({rhs}))'
        raise TVCheckError(f'Unsupported binop in cert site expr: {e}')
    raise TVCheckError(f'Unsupported cert site operand expr: {e}')


def _render_post_assign_cmachine(stmts: list[dict[str, Any]], upto_idx: int, base_var: str = 'c') -> str:
    cur = base_var
    for s in stmts[:upto_idx]:
        if s['kind'] != 'set_svar':
            raise TVCheckError(f'Unsupported preceding stmt in cert action: {s}')
        val = s['value']
        if val['kind'] == 'rt_arith':
            op_sym = '+' if val['op'] == 'add' else '-'
            l_s = _render_c_expr_with_cmid(val['lhs'], cur)
            r_s = _render_c_expr_with_cmid(val['rhs'], cur)
            rhs_s = f'(({l_s}) {op_sym} ({r_s}))'
        else:
            rhs_s = _render_c_expr_with_cmid(val, cur)
        cur = f'(setCVar {cur} {s["slot"]} {rhs_s})'
    return cur


def _count_and_conjuncts(expr: Any) -> int:
    if isinstance(expr, dict) and expr.get('op') == 'and':
        args = expr.get('args', [])
        return sum(_count_and_conjuncts(a) for a in args)
    return 1


def _count_inv_conjuncts(model: dict[str, Any]) -> int:
    invs = model.get('invariants', [])
    if not invs:
        return 0
    return sum(_count_and_conjuncts(inv['assert']) for inv in invs)


INT64_MIN = -9223372036854775808
INT64_MAX = 9223372036854775807


def _extract_inv_bounds(model: dict[str, Any], var_names: list[str]) -> dict[int, tuple[int | None, int | None]]:
    """Extract simple conservative [lo, hi] integer bounds from IR invariants."""
    bounds: dict[int, tuple[int | None, int | None]] = {i: (None, None) for i in range(len(var_names))}

    def _update(slot: int, lo: int | None = None, hi: int | None = None) -> None:
        cur_lo, cur_hi = bounds[slot]
        if lo is not None:
            cur_lo = lo if cur_lo is None else max(cur_lo, lo)
        if hi is not None:
            cur_hi = hi if cur_hi is None else min(cur_hi, hi)
        bounds[slot] = (cur_lo, cur_hi)

    def _walk(expr: Any) -> None:
        if not isinstance(expr, dict):
            return
        op = expr.get('op')
        args = expr.get('args', [])
        if op == 'and':
            for a in args:
                _walk(a)
            return
        if op in ('ge', 'le', 'gt', 'lt', 'eq') and len(args) == 2:
            a, b = args
            if isinstance(a, dict) and 'var' in a and isinstance(b, int) and not isinstance(b, bool):
                if a['var'] in var_names:
                    s = var_names.index(a['var'])
                    if op == 'ge':
                        _update(s, lo=b)
                    elif op == 'gt':
                        _update(s, lo=b + 1)
                    elif op == 'le':
                        _update(s, hi=b)
                    elif op == 'lt':
                        _update(s, hi=b - 1)
                    elif op == 'eq':
                        _update(s, lo=b, hi=b)
            elif isinstance(b, dict) and 'var' in b and isinstance(a, int) and not isinstance(a, bool):
                if b['var'] in var_names:
                    s = var_names.index(b['var'])
                    if op == 'le':
                        _update(s, lo=a)
                    elif op == 'lt':
                        _update(s, lo=a + 1)
                    elif op == 'ge':
                        _update(s, hi=a)
                    elif op == 'gt':
                        _update(s, hi=a - 1)
                    elif op == 'eq':
                        _update(s, lo=a, hi=a)

    for inv in model.get('invariants', []):
        _walk(inv.get('assert'))
    return bounds


def _apply_guard_bounds(guard: Any, var_names: list[str], bounds: dict[int, tuple[int | None, int | None]]) -> dict[int, tuple[int | None, int | None]]:
    out = dict(bounds)

    def _upd(slot: int, lo: int | None = None, hi: int | None = None) -> None:
        clo, chi = out[slot]
        if lo is not None:
            clo = lo if clo is None else max(clo, lo)
        if hi is not None:
            chi = hi if chi is None else min(chi, hi)
        out[slot] = (clo, chi)

    def _walk(expr: Any, pos: bool) -> None:
        if not isinstance(expr, dict):
            return
        op = expr.get('op')
        args = expr.get('args', [])
        if op == 'not' and len(args) == 1:
            _walk(args[0], not pos)
            return
        if op == 'and' and pos:
            for a in args:
                _walk(a, True)
            return
        if op == 'or' and not pos:
            for a in args:
                _walk(a, False)
            return
        if op in ('ge', 'le', 'gt', 'lt', 'eq') and len(args) == 2:
            a, b = args
            if isinstance(a, dict) and 'var' in a and isinstance(b, int) and not isinstance(b, bool) and a['var'] in var_names:
                s = var_names.index(a['var'])
                eff = op if pos else {'ge': 'lt', 'gt': 'le', 'le': 'gt', 'lt': 'ge', 'eq': 'ne'}[op]
                if eff == 'ge':
                    _upd(s, lo=b)
                elif eff == 'gt':
                    _upd(s, lo=b + 1)
                elif eff == 'le':
                    _upd(s, hi=b)
                elif eff == 'lt':
                    _upd(s, hi=b - 1)
                elif eff == 'eq':
                    _upd(s, lo=b, hi=b)

    _walk(guard, True)
    return out


def _detect_rule_overflow_conds(
    model: dict[str, Any],
    var_names: list[str],
) -> dict[int, list[dict[str, Any]]]:
    """Identify rules with integer add/sub whose IR bounds do not guarantee signed 64-bit safety."""
    inv_bounds = _extract_inv_bounds(model, var_names)
    risks: dict[int, list[dict[str, Any]]] = {}

    def _interval(expr: Any, env: dict[int, tuple[int | None, int | None]]) -> tuple[int | None, int | None]:
        if isinstance(expr, int) and not isinstance(expr, bool):
            return (expr, expr)
        if isinstance(expr, dict) and 'var' in expr and expr['var'] in var_names:
            return env.get(var_names.index(expr['var']), (None, None))
        if isinstance(expr, dict) and expr.get('op') in ('add', 'sub'):
            l0, l1 = _interval(expr['args'][0], env)
            r0, r1 = _interval(expr['args'][1], env)
            if expr['op'] == 'add':
                lo = None if (l0 is None or r0 is None) else l0 + r0
                hi = None if (l1 is None or r1 is None) else l1 + r1
            else:
                lo = None if (l0 is None or r1 is None) else l0 - r1
                hi = None if (l1 is None or r0 is None) else l1 - r0
            return (lo, hi)
        return (None, None)

    def _in_i64(iv: tuple[int | None, int | None]) -> bool:
        lo, hi = iv
        return lo is not None and hi is not None and lo >= INT64_MIN and hi <= INT64_MAX

    def _expr_lean(expr: Any, state_expr: str) -> str:
        if isinstance(expr, int) and not isinstance(expr, bool):
            return _lean_int(expr)
        if isinstance(expr, dict) and 'var' in expr:
            return f'({state_expr}).vars {var_names.index(expr["var"])}'
        if isinstance(expr, dict) and expr.get('op') == 'add':
            return f'(({_expr_lean(expr["args"][0], state_expr)}) + ({_expr_lean(expr["args"][1], state_expr)}))'
        if isinstance(expr, dict) and expr.get('op') == 'sub':
            return f'(({_expr_lean(expr["args"][0], state_expr)}) - ({_expr_lean(expr["args"][1], state_expr)}))'
        raise TVCheckError(f'Unsupported expr in overflow condition: {expr}')

    for ri, r in enumerate(model.get('transitions', [])):
        env = _apply_guard_bounds(r.get('guard'), var_names, inv_bounds)
        cur_state = '{ c with nowMs := nowMs }'
        r_risks: list[dict[str, Any]] = []
        for ai, act in enumerate(r.get('actions', [])):
            if 'set' not in act:
                continue
            slot = var_names.index(act['set']['var'])
            val = act['set']['value']
            if isinstance(val, dict) and val.get('op') in ('add', 'sub'):
                iv = _interval(val, env)
                if not _in_i64(iv):
                    op = val['op']
                    r_risks.append({
                        'rule_index': ri,
                        'rule_id': r.get('id', f'rule_{ri}'),
                        'stmt_index': ai,
                        'target_var': var_names[slot],
                        'target_slot': slot,
                        'op': op,
                        'op_sym': '+' if op == 'add' else '-',
                        'lhs_lean': _expr_lean(val['args'][0], cur_state),
                        'rhs_lean': _expr_lean(val['args'][1], cur_state),
                        'interval': list(iv),
                    })
                    env[slot] = (INT64_MIN, INT64_MAX)
                else:
                    env[slot] = iv
            else:
                env[slot] = _interval(val, env)
            cur_state = f'(setCVar {cur_state} {slot} {_expr_lean(val, cur_state)})'
        if r_risks:
            risks[ri] = r_risks
    return risks


def _render_lean_proof_file(
    *,
    model: dict[str, Any],
    approved_src: str,
    modes: list[str],
    parsed_by_mode: dict[str, dict[str, Any]],
    cert_site_records: list[dict[str, Any]],
    rule_overflow_conds: dict[int, list[dict[str, Any]]] | None = None,
) -> tuple[str, list[str]]:
    states = list(model['states'])
    events = list(model['events'].keys())
    var_names = list(model['variables'].keys())
    num_states = len(states)
    num_vars = len(var_names)
    num_events = len(events)
    rules = model['transitions']
    n_inv_conjuncts = _count_inv_conjuncts(model)
    rule_ovf = rule_overflow_conds if rule_overflow_conds is not None else _detect_rule_overflow_conds(model, var_names)
    has_ovf_risks = bool(rule_ovf)

    approved_exprs = [f'Approved.{m}' for m in re.findall(r'^def (e\d+)\b', approved_src, re.MULTILINE)]
    approved_rules = [f'Approved.{m}' for m in re.findall(r'^def (rule_\d+)\b', approved_src, re.MULTILINE)]
    ir_simp_extra = ', '.join(approved_rules + approved_exprs)
    ir_simp_prefix = f'{ir_simp_extra}, ' if ir_simp_extra else ''

    hvs_unpack = '\n'.join(
        [f'  have hvs_{i} := hrel.2.2.2.2 {i} (by decide)' for i in range(num_vars)]
    )
    hvs_eq_list = [f'hvs_{i}.1' for i in range(num_vars)]
    hvs_eq_rws = ', '.join(hvs_eq_list)
    hvs_eq_suffix = f', {hvs_eq_rws}' if hvs_eq_rws else ''
    hvs_all_rws = ', '.join(f'hvs_{i}.1, hvs_{i}.2' for i in range(num_vars))
    hvs_all_suffix = f', {hvs_all_rws}' if hvs_all_rws else ''

    # Distinct slot inequalities so `setCVar` simplifies cleanly for any number of vars
    slot_ne_list: list[str] = []
    for i in range(num_vars):
        for j in range(num_vars):
            if i != j:
                slot_ne_list.append(f'show ({i} : Nat) ≠ {j} by decide')
    slot_ne_rws = ', '.join(slot_ne_list)
    slot_ne_suffix = f', {slot_ne_rws}' if slot_ne_rws else ''

    # Map (state_idx, event_idx) -> list of matching rule indices from IR
    rule_lookup: dict[tuple[int, int], list[int]] = {}
    for ri, r in enumerate(rules):
        si = states.index(r['from'])
        ei = events.index(r['event'])
        rule_lookup.setdefault((si, ei), []).append(ri)

    def _ir_int_expr(expr: Any, state_expr: str) -> str:
        if isinstance(expr, bool):
            return '1' if expr else '0'
        if isinstance(expr, int):
            return _lean_int(expr)
        if isinstance(expr, dict):
            if 'var' in expr:
                slot = var_names.index(expr['var'])
                return f'({state_expr}).vars {slot}'
            op = expr.get('op')
            args = expr.get('args', [])
            if op == 'add':
                return f'(({_ir_int_expr(args[0], state_expr)}) + ({_ir_int_expr(args[1], state_expr)}))'
            if op == 'sub':
                return f'(({_ir_int_expr(args[0], state_expr)}) - ({_ir_int_expr(args[1], state_expr)}))'
            if op == 'neg':
                return f'(-({_ir_int_expr(args[0], state_expr)}))'
        raise TVCheckError(f'Unsupported IR integer expr for post-state witness: {expr}')

    def _ir_post_cmachine(rule_def: dict[str, Any], base: str = '{ c with nowMs := nowMs }') -> str:
        cur = base
        for act in rule_def.get('actions', []):
            if 'set' in act:
                slot = var_names.index(act['set']['var'])
                rhs = _ir_int_expr(act['set']['value'], cur)
                cur = f'(setCVar {cur} {slot} {rhs})'
            else:
                raise TVCheckError(f'Unsupported IR action in scalar subset: {act}')
        to_st = states.index(rule_def['to'])
        return f'{{ {cur} with state := {to_st} }}'

    def _unpack_hinv_lines(ind: str) -> list[str]:
        if n_inv_conjuncts == 0:
            return [f'{ind}have hinv := hadm.valid']
        out = [
            f'{ind}have hinv := hadm.valid',
            f'{ind}simp [invariantsHold, Approved.model, {ir_simp_prefix}'
            f'FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, '
            f'FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, '
            f'equalValue_int_eq, equalValue_int_ne] at hinv',
            f'{ind}dsimp only [FormalSpecAgent.TypedIR.Value] at hinv',
            f'{ind}try simp only [and_assoc] at hinv',
        ]
        if n_inv_conjuncts > 1:
            names = ', '.join(f'hinv_{k}' for k in range(n_inv_conjuncts))
            out.append(f'{ind}rcases hinv with ⟨{names}⟩')
        else:
            out.append(f'{ind}rename_i; have hinv_0 := hinv')
        # Normalize any remaining `decide P = true/false` conjuncts via polymorphic helpers
        for k in range(n_inv_conjuncts):
            out.append(
                f'{ind}try (first | have hinv_p{k} := of_decide_eq_true hinv_{k} '
                f'| have hinv_p{k} := of_decide_eq_false hinv_{k})'
            )
        return out

    def _unpack_hg_lines(ind: str, ri: int, hg_var: str = 'hg', out_var: str = 'hg0') -> list[str]:
        return [
            f'{ind}have {out_var}_s := {hg_var}',
            f'{ind}simp [Approved.rule_{ri}, {ir_simp_prefix}'
            f'FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, '
            f'FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, '
            f'equalValue_int_eq, equalValue_int_ne] at {out_var}_s',
            f'{ind}try dsimp only [FormalSpecAgent.TypedIR.Value] at {out_var}_s',
            f'{ind}have {out_var} := by first | exact of_decide_eq_false {out_var}_s | exact of_decide_eq_true {out_var}_s | exact of_not_decide_false _ {out_var}_s | exact of_not_decide_true _ {out_var}_s | exact {out_var}_s',
        ]

    def _emit_inv_list_ok(ind: str, cfg_n: str, mod_n: str, c_state_expr: str, inv_exprs: list[dict[str, Any]], lemma_name: str, extra_hyps: str = '') -> list[str]:
        extra = f', {extra_hyps}' if extra_hyps else ''
        hm_params = ' '.join(f'(hm_{i} : m.vars {i} = ({c_state_expr}).vars {i})' for i in range(num_vars))
        hm_rws = ', '.join(f'hm_{i}' for i in range(num_vars))
        hm_suffix = f', {hm_rws}' if hm_rws else ''
        out = [
            f'{ind}have {lemma_name}_gen : ∀ (m : CMachine), ' + ' → '.join(f'm.vars {i} = ({c_state_expr}).vars {i}' for i in range(num_vars)) + (f' → ' if num_vars > 0 else '') + f'evalInvList {cfg_n} m FSA_OK {mod_n}.invariants = some (true, FSA_OK) := by',
            f'{ind}  intro m ' + ' '.join(f'hm_{i}' for i in range(num_vars)),
            f'{ind}  dsimp only [{mod_n}]',
        ]
        for inv_i, _ in enumerate(inv_exprs):
            out.append(f'{ind}  apply evalInvList_cons_ok')
            out.append(f'{ind}  · simp only [evalExpr, setCVar, Option.bind, Bind.bind{hm_suffix}{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}]')
            out.append(f'{ind}    repeat (first')
            out.append(f'{ind}      | rw [fsaAdd_no_overflow _ _ (by unfold inI64 Int64Min Int64Max; omega)]')
            out.append(f'{ind}      | rw [fsaSub_no_overflow _ _ (by unfold inI64 Int64Min Int64Max; omega)])')
            out.append(f'{ind}    simp [FSA_OK]')
            out.append(f'{ind}    repeat\' (first | apply And.intro | omega | (split <;> first | omega | simp))')
        out.append(f'{ind}  · rfl')
        hm_args = ' '.join(['_'] + ['rfl'] * num_vars)
        out.append(f'{ind}have {lemma_name} := {lemma_name}_gen {hm_args}')
        return out

    def _emit_c_norm_and_bucket(
        ind: str,
        cfg_n: str,
        mod_n: str,
        ei: int,
        si: int,
        tables: dict[str, Any],
    ) -> tuple[list[str], int | None, list[int]]:
        se_bkt = tables['se_bkt']
        bid = se_bkt[si][ei] if si < len(se_bkt) and ei < len(se_bkt[si]) else -1
        out = [
            f'{ind}unfold evalStepWs evalAdvanceOne fsaNormEventArgsZero',
            f'{ind}rw [hrel.2.1]',
            f'{ind}have hnorm : (if ({ei} : Int) ≥ 0 then if ({ei} : Int) ≥ Int.ofNat {mod_n}.numEvents ∨ {mod_n}.eventOrigin.getD ({ei} : Int).toNat 1 ≠ 0 ∨ (0 : Int) ≠ {mod_n}.eventNfields.getD ({ei} : Int).toNat (-1) then FSA_ERR_INVALID_ARG else FSA_OK else if (0 : Int) ≠ 0 then FSA_ERR_INVALID_ARG else FSA_OK) = FSA_OK := by decide',
            f'{ind}rw [hnorm]',
            f'{ind}simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnotlt, show ¬ ({ei} : Int) < 0 by decide, show ({ei} : Int) ≥ 0 by decide, evalFire, hst_c]',
        ]
        if bid < 0:
            out.append(f'{ind}have hlu : lookupBucketId {mod_n} (Int.ofNat {si}) {ei} = none := by decide')
            out.append(f'{ind}rw [hlu]; dsimp only')
            return out, None, []
        off = tables['bkt_off'][bid]
        length = tables['bkt_len'][bid]
        brules = list(tables['bkt_rules'][off : off + length])
        out.append(f'{ind}have hlu : lookupBucketId {mod_n} (Int.ofNat {si}) {ei} = some {bid} := by decide')
        out.append(f'{ind}rw [hlu]; dsimp only')
        out.append(f'{ind}have hbs : bucketSlice {mod_n} {bid} = {brules} := by decide')
        out.append(f'{ind}rw [hbs]')
        return out, bid, brules

    def _c_step_matching_lines(
        ind: str,
        cfg_n: str,
        mod_n: str,
        parsed_mode: dict[str, Any],
        ri: int,
        si: int,
        ei: int,
        post_c: str,
        guard_holds: bool,
        has_guard_hyp: bool,
        eq_goal_mode: bool = False,
        extra_hg_vars: list[str] | None = None,
        overflow_fail: bool = False,
    ) -> list[str]:
        tables = parsed_mode['tables']
        bodies = parsed_mode['parsed_bodies']
        gi = tables['rule_gidx'][ri]
        ai = tables['rule_aidx'][ri]
        to_st = tables['rule_to_state'][ri]
        check_conflicts = int(parsed_mode['build_config']['macros'].get(f'{parsed_mode["module_prefix"].upper()}_CHECK_CONFLICTS', 0)) != 0
        check_invs = int(parsed_mode['build_config']['macros'].get(f'{parsed_mode["module_prefix"].upper()}_CHECK_INVARIANTS', 0)) != 0
        atomic_rb = int(parsed_mode['build_config']['macros'].get(f'{parsed_mode["module_prefix"].upper()}_ATOMIC_ROLLBACK', 0)) != 0
        all_hgs = (['hg0'] if has_guard_hyp else []) + list(extra_hg_vars or [])
        hg_extra = (', ' + ', '.join(all_hgs)) if all_hgs else ''

        out: list[str] = [
            f'{ind}have hst_c : c.state = {si} := by rw [hrel.1, hsi{si}]',
        ]
        if guard_holds:
            out.append(
                f'{ind}have hg_eval : evalGuard {cfg_n} {mod_n} {{ state := {si}, nowMs := nowMs, vars := c.vars }} FSA_OK {gi} = some (true, FSA_OK) := by'
            )
            out.append(
                f'{ind}  simp [evalGuard, {mod_n}, evalExpr{hvs_eq_suffix}{hg_extra}, FSA_OK]; try omega'
            )
            acts = bodies['run_action']['actions'][ai]
            lean_acts = _lean_assign_list(acts)
            def _emit_stmt_arith_rws(r_ind: str, is_ovf_fail: bool) -> None:
                sa_flag = parsed_mode['build_config']['macros'].get('FSA_STRICT') != 'UNDEFINED' and int(parsed_mode['build_config']['macros'].get('FSA_STRICT', 0)) != 0
                out.append(f'{r_ind}have hsa : {cfg_n}.strictArith = {"true" if sa_flag else "false"} := rfl')
                out.append(f'{r_ind}simp only [evalAssigns, evalExpr, setCVar, Option.bind, Bind.bind, hsa, Bool.false_eq_true, ite_self{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}]')
                for st in acts:
                    val = st.get('value', {})
                    if val.get('kind') != 'rt_arith':
                        continue
                    op = val['op']
                    cert = bool(val.get('certified'))
                    if cert and not sa_flag:
                        th = 'fsaAddCertFast_eq_fsaAdd' if op == 'add' else 'fsaSubCertFast_eq_fsaSub'
                        out.append(f'{r_ind}rw [({th} _ _ (by unfold inI64 Int64Min Int64Max at *; omega) (by unfold inI64 Int64Min Int64Max at *; omega) (by unfold inI64 Int64Min Int64Max at *; omega)).1]')
                        out.append(f'{r_ind}try dsimp only')
                        out.append(f'{r_ind}try simp only [Option.bind, Bind.bind, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}]')
                    else:
                        if is_ovf_fail:
                            th_ok = 'fsaAdd_no_overflow' if op == 'add' else 'fsaSub_no_overflow'
                            th_ov = 'fsaAdd_overflow' if op == 'add' else 'fsaSub_overflow'
                            ok_tag = 'hsum' if op == 'add' else 'hdiff'
                            solve_side = f'unfold inI64 Int64Min Int64Max at *; (try simp only [setCVar{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}] at *); all_goals omega'
                            out.append(f'{r_ind}first')
                            out.append(f'{r_ind}  | (rw [{th_ok}]; (case {ok_tag} => {solve_side}))')
                            out.append(f'{r_ind}  | (rw [{th_ov}]; (case ha => {solve_side}); (case hb => {solve_side}); (case hover => {solve_side}))')
                        else:
                            th_ok = 'fsaAdd_no_overflow' if op == 'add' else 'fsaSub_no_overflow'
                            out.append(f'{r_ind}rw [{th_ok}]; rotate_left 1')
                            out.append(f'{r_ind}· unfold inI64 Int64Min Int64Max at *; try simp only [setCVar{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}] at *; omega')
                        out.append(f'{r_ind}try dsimp only')
                        out.append(f'{r_ind}try simp only [Option.bind, Bind.bind, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}]')

            if overflow_fail:
                out.append(
                    f'{ind}have hact : ∃ mFail, evalRunAction {cfg_n} {mod_n} {{ state := {si}, nowMs := nowMs, vars := c.vars }} FSA_OK {ai} {to_st} = some (false, mFail, FSA_ERR_OVERFLOW) := by'
                )
                out.append(f'{ind}  first')
                out.append(f'{ind}    | (exfalso; unfold inI64 Int64Min Int64Max at *; (try simp only [setCVar{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}] at *); omega)')
                out.append(f'{ind}    | (')
                out.append(f'{ind}      unfold evalRunAction')
                out.append(f'{ind}      have hacts : {mod_n}.actions[{ai}]? = some {lean_acts} := rfl')
                out.append(f'{ind}      rw [hacts]; dsimp only')
                _emit_stmt_arith_rws(f'{ind}      ', is_ovf_fail=True)
                out.append(f'{ind}      simp [Option.bind, Bind.bind, FSA_OK, FSA_ERR_OVERFLOW]')
                out.append(f'{ind}      all_goals exact ⟨_, rfl⟩')
                out.append(f'{ind}      )')
            else:
                out.append(
                    f'{ind}have hact : evalRunAction {cfg_n} {mod_n} {{ state := {si}, nowMs := nowMs, vars := c.vars }} FSA_OK {ai} {to_st} = some (true, {post_c}, FSA_OK) := by'
                )
                out.append(f'{ind}  unfold evalRunAction')
                out.append(f'{ind}  have hacts : {mod_n}.actions[{ai}]? = some {lean_acts} := rfl')
                out.append(f'{ind}  rw [hacts]; dsimp only')
                if acts:
                    _emit_stmt_arith_rws(f'{ind}  ', is_ovf_fail=False)
                    out.append(f'{ind}  try simp only [setCVar, Option.bind, Bind.bind{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}]')
                else:
                    out.append(f'{ind}  simp only [evalAssigns, Option.bind, Bind.bind]')
                if check_invs:
                    inv_exprs = bodies['check_inv_err'] or []
                    out.extend(_emit_inv_list_ok(
                        f'{ind}  ', cfg_n, mod_n, post_c, inv_exprs, 'hinv_all'
                    ))
                    out.append(f'{ind}  have hci : {cfg_n}.checkInvariants = true := rfl')
                    out.append(f'{ind}  simp only [hci, ite_self, Option.bind, Bind.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]')
                    out.append(f'{ind}  rw [hinv_all_gen]')
                    for _ in range(num_vars):
                        out.append(f'{ind}  · simp [setCVar{slot_ne_suffix}{hvs_eq_suffix}]')
                    out.append(f'{ind}  try simp [Option.bind, Bind.bind, if_t_t, {cfg_n}, setCVar{hvs_eq_suffix}]')
                else:
                    out.append(f'{ind}  have hci : {cfg_n}.checkInvariants = false := rfl')
                    out.append(f'{ind}  simp only [hci, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]')
                    out.append(f'{ind}  try simp [setCVar{hvs_eq_suffix}]')
        else:
            out.append(
                f'{ind}have hg_eval : evalGuard {cfg_n} {mod_n} {{ state := {si}, nowMs := nowMs, vars := c.vars }} FSA_OK {gi} = some (false, FSA_OK) := by'
            )
            out.append(
                f'{ind}  simp [evalGuard, {mod_n}, evalExpr{hvs_eq_suffix}{hg_extra}, FSA_OK]; try omega'
            )

        norm_lines, bid, brules = _emit_c_norm_and_bucket(ind, cfg_n, mod_n, ei, si, tables)
        out.extend(norm_lines)
        if bid is None:
            # Rule missing in bucket — will fail semantically if rule should fire
            out.append(f'{ind}have hcc : {cfg_n}.checkConflicts = {"true" if check_conflicts else "false"} := rfl')
            out.append(f'{ind}have har : {cfg_n}.atomicRollback = {"true" if atomic_rb else "false"} := rfl')
            out.append(f'{ind}simp [Option.bind, Bind.bind, hcc, har, FSA_OK, FSA_ERR_UNCOVERED]')
            return out

        for k, br in enumerate(brules):
            bgi = tables['rule_gidx'][br]
            out.append(f'{ind}rw [evalBucketAux_cons]')
            out.append(f'{ind}have hgd_{k} : {mod_n}.ruleGidx.getD {br} 999999 = {bgi} := by decide')
            out.append(f'{ind}rw [hgd_{k}]')
            if br == ri:
                out.append(f'{ind}rw [hg_eval]')
                out.append(f'{ind}have hcc_{k} : {cfg_n}.checkConflicts = {"true" if check_conflicts else "false"} := rfl')
                out.append(f'{ind}simp only [Option.bind, Bind.bind, hcc_{k}, Bool.false_eq_true, ↓reduceIte]')
                if not check_conflicts:
                    break
            else:
                out.append(
                    f'{ind}have hg_other_{k} : evalGuard {cfg_n} {mod_n} {{ state := {si}, nowMs := nowMs, vars := c.vars }} FSA_OK {bgi} = some (false, FSA_OK) := by'
                )
                out.append(
                    f'{ind}  simp [evalGuard, {mod_n}, evalExpr{hvs_eq_suffix}{hg_extra}, FSA_OK]; try omega'
                )
                out.append(f'{ind}rw [hg_other_{k}]')
                out.append(f'{ind}simp only [Option.bind, Bind.bind, Bool.false_eq_true, ↓reduceIte]')
        out.append(f'{ind}try rw [evalBucketAux_nil]')
        if guard_holds and overflow_fail:
            out.append(f'{ind}have har_ovf : {cfg_n}.atomicRollback = {"true" if atomic_rb else "false"} := rfl')
            out.append(f'{ind}simp only [Option.bind, Bind.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]')
            out.append(f'{ind}have hai : {mod_n}.ruleAidx.getD (Int.ofNat {ri}).toNat 999999 = {ai} := by decide')
            out.append(f'{ind}have hts : {mod_n}.ruleToState.getD (Int.ofNat {ri}).toNat 0 = {to_st} := by decide')
            out.append(f'{ind}rcases hact with ⟨mFail, hact_eq⟩')
            out.append(f'{ind}rw [hai, hts, hact_eq]')
            if atomic_rb:
                out.append(f'{ind}simp [Option.bind, Bind.bind, har_ovf, FSA_OK, FSA_ERR_OVERFLOW]')
            else:
                out.append(f'{ind}refine ⟨mFail, by simp [Option.bind, Bind.bind, har_ovf, FSA_OK, FSA_ERR_OVERFLOW], fun hrb => by simp [har_ovf] at hrb⟩')
        elif guard_holds:
            out.append(f'{ind}simp only [Option.bind, Bind.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]')
            out.append(f'{ind}have hai : {mod_n}.ruleAidx.getD (Int.ofNat {ri}).toNat 999999 = {ai} := by decide')
            out.append(f'{ind}have hts : {mod_n}.ruleToState.getD (Int.ofNat {ri}).toNat 0 = {to_st} := by decide')
            out.append(f'{ind}rw [hai, hts, hact]')
            out.append(f'{ind}simp [Option.bind, Bind.bind, setCVar{hvs_eq_suffix}]')
        else:
            out.append(f'{ind}have hcc_f : {cfg_n}.checkConflicts = {"true" if check_conflicts else "false"} := rfl')
            out.append(f'{ind}have har_f : {cfg_n}.atomicRollback = {"true" if atomic_rb else "false"} := rfl')
            out.append(f'{ind}simp [Option.bind, Bind.bind, hcc_f, har_f, hst_c, FSA_OK, FSA_ERR_UNCOVERED]')
        return out

    def _c_step_uncovered_lines(
        ind: str,
        cfg_n: str,
        mod_n: str,
        parsed_mode: dict[str, Any],
        si: int,
        ei: int,
        extra_hg_vars: list[str] | None = None,
    ) -> list[str]:
        tables = parsed_mode['tables']
        check_conflicts = int(parsed_mode['build_config']['macros'].get(f'{parsed_mode["module_prefix"].upper()}_CHECK_CONFLICTS', 0)) != 0
        atomic_rb = int(parsed_mode['build_config']['macros'].get(f'{parsed_mode["module_prefix"].upper()}_ATOMIC_ROLLBACK', 0)) != 0
        out = [f'{ind}have hst_c : c.state = {si} := by rw [hrel.1, hsi{si}]']
        norm_lines, bid, brules = _emit_c_norm_and_bucket(ind, cfg_n, mod_n, ei, si, tables)
        out.extend(norm_lines)
        if bid is not None and brules:
            for k, br in enumerate(brules):
                bgi = tables['rule_gidx'][br]
                hg_ex = (', ' + ', '.join(extra_hg_vars)) if extra_hg_vars else ''
                out.append(f'{ind}rw [evalBucketAux_cons]')
                out.append(f'{ind}have hgd_{k} : {mod_n}.ruleGidx.getD {br} 999999 = {bgi} := by decide')
                out.append(f'{ind}rw [hgd_{k}]')
                if extra_hg_vars:
                    out.append(f'{ind}have hgf_{k} : evalGuard {cfg_n} {mod_n} {{ state := {si}, nowMs := nowMs, vars := c.vars }} FSA_OK {bgi} = some (false, FSA_OK) := by')
                    out.append(f'{ind}  simp [evalGuard, {mod_n}, evalExpr{hvs_eq_suffix}{hg_ex}, FSA_OK]; try omega')
                    out.append(f'{ind}rw [hgf_{k}]')
                    out.append(f'{ind}simp only [Option.bind, Bind.bind, Bool.false_eq_true, ↓reduceIte]')
            out.append(f'{ind}try rw [evalBucketAux_nil]')
        out.append(f'{ind}have hcc : {cfg_n}.checkConflicts = {"true" if check_conflicts else "false"} := rfl')
        out.append(f'{ind}have har : {cfg_n}.atomicRollback = {"true" if atomic_rb else "false"} := rfl')
        out.append(f'{ind}simp [Option.bind, Bind.bind, hcc, har, hst_c, FSA_OK, FSA_ERR_UNCOVERED]')
        return out

    lines: list[str] = [
        'import Approved',
        'import CArtifact',
        '',
        'set_option linter.unusedSimpArgs false',
        'set_option maxRecDepth 16384',
        '',
        'namespace TVProof',
        'open FormalSpecAgent.TVRuntime',
        'open FormalSpecAgent.TVCore',
        'open FormalSpecAgent.TypedIR',
        'open FormalSpecAgent.TypedMachine',
        'open FormalSpecAgent.BatchMachine',
        'open FormalSpecAgent.BatchTotality',
        'open Approved',
        'open CArtifact',
        '',
        f'def numVars : Nat := {num_vars}',
        '',
        'private theorem equalValue_int_eq (a b : Int) :',
        '    FormalSpecAgent.TypedIR.equalValue .integer a b = true ↔ a = b := by',
        '  simp [FormalSpecAgent.TypedIR.equalValue]',
        '',
        'private theorem equalValue_int_ne (a b : Int) :',
        '    FormalSpecAgent.TypedIR.equalValue .integer a b = false ↔ a ≠ b := by',
        '  simp [FormalSpecAgent.TypedIR.equalValue]',
        '',
        'private theorem of_not_decide_false {p : Prop} (d : Decidable p) (h : ¬ (@decide p d = false)) : p := by',
        '  cases d with',
        '  | isTrue hp => exact hp',
        '  | isFalse _ => exact absurd rfl h',
        '',
        'private theorem of_not_decide_true {p : Prop} (d : Decidable p) (h : ¬ (@decide p d = true)) : ¬ p := by',
        '  cases d with',
        '  | isTrue _ => exact absurd rfl h',
        '  | isFalse hn => exact hn',
        '',
        'private theorem evalBucketAux_nil (cfg : CRuntimeCfg) (cm : CModule) (m : CMachine) (err : Int) (mi : Int) (cnt : Nat) :',
        '    evalBucketAux cfg cm m err [] mi cnt = some (mi, cnt, err) := rfl',
        '',
        'private theorem evalBucketAux_cons (cfg : CRuntimeCfg) (cm : CModule) (m : CMachine) (err : Int) (r : Nat) (rest : List Nat) (mi : Int) (cnt : Nat) :',
        '    evalBucketAux cfg cm m err (r :: rest) mi cnt =',
        '      Option.bind (evalGuard cfg cm m err (cm.ruleGidx.getD r 999999)) (fun p =>',
        '        if p.1 then',
        '          if cfg.checkConflicts then evalBucketAux cfg cm m p.2 rest (Int.ofNat r) (cnt + 1)',
        '          else some (Int.ofNat r, cnt + 1, p.2)',
        '        else evalBucketAux cfg cm m p.2 rest mi cnt) := rfl',
        '',
        'private theorem evalInvList_cons_ok (cfg : CRuntimeCfg) (m : CMachine) (inv : CExpr) (rest : List CExpr)',
        '    (h1 : evalExpr cfg m FSA_OK inv = some (1, FSA_OK))',
        '    (h2 : evalInvList cfg m FSA_OK rest = some (true, FSA_OK)) :',
        '    evalInvList cfg m FSA_OK (inv :: rest) = some (true, FSA_OK) := by',
        '  unfold evalInvList',
        '  rw [h1]',
        '  simpa [FSA_OK] using h2',
        '',
        'theorem admitted_vars_bounds (s : Snapshot)',
        '    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s) :',
        '    invariantsHold Approved.model s = true :=',
        '  hadm.valid',
        '',
    ]
    theorem_names: list[str] = []

    def _add_thm(name: str) -> None:
        theorem_names.append(name)

    def _emit_ir_tick_inv_check(ind: str, cfg_n: str, mod_n: str, parsed_mode: dict[str, Any]) -> list[str]:
        check_invs = int(parsed_mode['build_config']['macros'].get(f'{parsed_mode["module_prefix"].upper()}_CHECK_INVARIANTS', 0)) != 0
        out = [
            f'{ind}unfold evalStepWs evalAdvanceOne fsaNormEventArgsZero',
            f'{ind}rw [hrel.2.1]',
            f'{ind}have hnorm : (if (-1 : Int) ≥ 0 then if (-1 : Int) ≥ Int.ofNat {mod_n}.numEvents ∨ {mod_n}.eventOrigin.getD (-1 : Int).toNat 1 ≠ 0 ∨ (0 : Int) ≠ {mod_n}.eventNfields.getD (-1 : Int).toNat (-1) then FSA_ERR_INVALID_ARG else FSA_OK else if (0 : Int) ≠ 0 then FSA_ERR_INVALID_ARG else FSA_OK) = FSA_OK := by decide',
            f'{ind}rw [hnorm]',
            f'{ind}simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnotlt, show ¬ (-1 : Int) ≥ 0 by decide]',
        ]
        if check_invs:
            inv_exprs = parsed_mode['parsed_bodies']['check_inv_err'] or []
            out.extend(_emit_inv_list_ok(ind, cfg_n, mod_n, '{ c with nowMs := nowMs }', inv_exprs, 'hinv_tick'))
            out.append(f'{ind}have hci : {cfg_n}.checkInvariants = true := rfl')
            out.append(f'{ind}simp only [hci, ↓reduceIte]')
            out.append(f'{ind}rw [show (0 : Int) = FSA_OK by rfl, hinv_tick]')
            out.append(f'{ind}simp [Option.bind, Bind.bind, FSA_OK]')
        else:
            out.append(f'{ind}have hci : {cfg_n}.checkInvariants = false := rfl')
            out.append(f'{ind}simp [hci, FSA_OK]')
        return out

    # Per-mode theorems
    for mode in modes:
        tag = 'fast' if mode == 'system-fast' else 'strict'
        cfg_n = f'cfg_{tag}'
        mod_n = f'cModule_{tag}'
        parsed_mode = parsed_by_mode[mode]

        # 1. init_refines
        t_init = f'init_refines_{tag}'
        init_var_branches = []
        for vi in range(num_vars):
            init_var_branches.append(f'    by_cases hi{vi} : i = {vi}')
            init_var_branches.append(
                f'    · subst hi{vi}; simp [evalInit, {cfg_n}, {mod_n}, evalAssigns, evalInvList, evalExpr, setCVar, zeroCMachine, Approved.initial, fsaAdd, fsaSub, FSA_OK, Int64Min, Int64Max, inI64]'
            )
        init_var_proof = '\n'.join(init_var_branches) + '\n    omega' if num_vars > 0 else '    omega'
        lines.extend([
            f'theorem {t_init} :',
            f'    ∃ c0, evalInit {cfg_n} {mod_n} = some (FSA_OK, c0) ∧',
            f'      StateRel numVars c0 Approved.initial ∧',
            f'      Admitted Approved.model Approved.declaredStates Approved.declaredTimers Approved.initial := by',
            f'  refine ⟨((evalInit {cfg_n} {mod_n}).map Prod.snd).getD zeroCMachine, ?_, ?_, ?_⟩',
            f'  · simp [evalInit, {cfg_n}, {mod_n}, evalAssigns, evalInvList, evalExpr, setCVar, zeroCMachine, fsaAdd, fsaSub, FSA_OK, Int64Min, Int64Max, inI64]',
            f'  · refine ⟨rfl, rfl, rfl, by decide, ?_⟩',
            f'    intro i hi',
            f'    unfold numVars at hi',
            init_var_proof,
            f'  · refine ⟨by decide, by decide, ?_, ?_⟩',
            f'    · intro te hte; simp [Approved.initial] at hte',
            f'    · simp [FormalSpecAgent.TimerRank.WellTimed, Approved.initial]',
            '',
        ])
        _add_thm(t_init)

        # 2. next_due_ms_refines
        t_nd = f'next_due_ms_refines_{tag}'
        lines.extend([
            f'theorem {t_nd} (c : CMachine) : evalNextDueMs {mod_n} c = -1 := rfl',
            '',
        ])
        _add_thm(t_nd)

        # 3. tick_one_ws_refines
        t_tick = f'tick_one_ws_refines_{tag}'
        lines.extend([
            f'theorem {t_tick} (c : CMachine) (s : Snapshot) (upToMs : Int)',
            f'    (hrel : StateRel numVars c s) :',
            f'    evalTickOneWs {cfg_n} {mod_n} c upToMs =',
            f'      if upToMs < s.now then some (-FSA_ERR_NONMONOTONIC, c, -1)',
            f'      else some (0, {{ c with nowMs := upToMs }}, -1) := by',
            f'  unfold evalTickOneWs evalAdvanceOne',
            f'  rw [hrel.2.1]',
            f'  by_cases hlt : upToMs < s.now <;> simp [hlt, {cfg_n}, FSA_OK, FSA_ERR_NONMONOTONIC]',
            '',
        ])
        _add_thm(t_tick)

        # 4. API rejection
        t_api = f'step_ws_api_reject_{tag}'
        api_cases = []
        for ei in range(num_events):
            api_cases.append(f'      by_cases h_e{ei} : ev = {ei}')
            api_cases.append(f'      · subst h_e{ei}; simp [{mod_n}, h2, FSA_OK, FSA_ERR_INVALID_ARG]')
        api_cases.append('      omega')
        lines.extend([
            f'theorem {t_api} (c : CMachine) (nowMs ev nargs : Int)',
            f'    (hbad : (ev ≥ 0 ∧ (ev ≥ {num_events} ∨ nargs ≠ 0)) ∨ (ev < 0 ∧ nargs ≠ 0)) :',
            f'    evalStepWs {cfg_n} {mod_n} c nowMs ev nargs = some (-FSA_ERR_INVALID_ARG, c, -1) := by',
            f'  unfold evalStepWs fsaNormEventArgsZero',
            f'  rcases hbad with ⟨hge, h1 | h2⟩ | ⟨hlt, hn⟩',
            f'  · simp [hge, {mod_n}, h1, FSA_OK, FSA_ERR_INVALID_ARG]',
            f'  · by_cases hev_ge : ev ≥ {num_events}',
            f'    · simp [hge, {mod_n}, hev_ge, FSA_OK, FSA_ERR_INVALID_ARG]',
            f'    ·',
            '\n'.join(api_cases),
            f'  · simp [show ¬ ev ≥ 0 by omega, hn, FSA_OK, FSA_ERR_INVALID_ARG]',
            '',
        ])
        _add_thm(t_api)

        # 5. Non-monotonic clock rejection
        t_nm = f'step_ws_nonmono_{tag}'
        nm_lines = [
            f'theorem {t_nm} (c : CMachine) (s : Snapshot) (nowMs ev : Int)',
            f'    (hrel : StateRel numVars c s) (hlt : nowMs < s.now)',
            f'    (hev : ev = -1 ∨ (0 ≤ ev ∧ ev < {num_events})) :',
            f'    evalStepWs {cfg_n} {mod_n} c nowMs ev 0 = some (-FSA_ERR_NONMONOTONIC, c, -1) := by',
            f'  rcases hev with rfl | ⟨h0, hlt_ev⟩',
            f'  · simp [evalStepWs, evalAdvanceOne, fsaNormEventArgsZero, {cfg_n}, {mod_n}, hrel.2.1, hlt, FSA_OK, FSA_ERR_NONMONOTONIC]',
        ]
        for ei in range(num_events):
            nm_lines.append(f'  · by_cases h_e{ei} : ev = {ei}' if ei == 0 else f'    by_cases h_e{ei} : ev = {ei}')
            nm_lines.append(f'    · subst h_e{ei}')
            nm_lines.append(f'      simp [evalStepWs, evalAdvanceOne, fsaNormEventArgsZero, {cfg_n}, {mod_n}, hrel.2.1, hlt, FSA_OK, FSA_ERR_NONMONOTONIC]')
        nm_lines.append('    omega')
        nm_lines.append('')
        lines.extend(nm_lines)
        _add_thm(t_nm)

        # 6. Helper var-bounds theorem
        lines.extend([
            f'theorem state_vars_eq_{tag} (c : CMachine) (s : Snapshot) (hrel : StateRel numVars c s) :',
            '    ' + ' ∧ '.join(f'(c.vars {i} = s.values.integers {i} ∧ inI64 (c.vars {i}))' for i in range(num_vars)) + ' := by',
            '  exact ⟨' + ', '.join(f'hrel.2.2.2.2 {i} (by decide)' for i in range(num_vars)) + '⟩' if num_vars > 0 else '  trivial',
            '',
        ])

        # 7. Single-step refinement theorem
        t_step_all = f'step_ws_refines_{tag}'
        lines.extend([
            f'theorem {t_step_all} (c : CMachine) (s : Snapshot) (nowMs ev : Int)',
            f'    (hrel : StateRel numVars c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 nowMs)',
            f'    (hle : s.now ≤ nowMs)',
            f'    (hev : ev = -1 ∨ (0 ≤ ev ∧ ev.toNat ∈ Approved.model.externalEvents)) :',
            f'    (if ev < 0 then',
            f'      ∃ c\' b, evalStepWs {cfg_n} {mod_n} c nowMs ev 0 = some (FSA_OK, c\', -1) ∧',
            f'        tick Approved.model s nowMs = .ok b ∧',
            f'        StateRel numVars c\' b.after ∧',
            f'        Admitted Approved.model Approved.declaredStates Approved.declaredTimers b.after',
            f'    else',
            f'      match dispatch Approved.model s ev.toNat zeroValues nowMs with',
            f'      | .ok b =>',
            *(
                [
                    f'        (∃ c\', evalStepWs {cfg_n} {mod_n} c nowMs ev 0 =',
                    f'          some (FSA_OK, c\', (b.trace.getLast?.map (fun t => Int.ofNat t.rule)).getD (-1)) ∧',
                    f'          StateRel numVars c\' b.after ∧',
                    f'          Admitted Approved.model Approved.declaredStates Approved.declaredTimers b.after) ∨',
                    f'        (∃ c\', evalStepWs {cfg_n} {mod_n} c nowMs ev 0 =',
                    f'          some (-FSA_ERR_OVERFLOW, c\', (b.trace.getLast?.map (fun t => Int.ofNat t.rule)).getD (-1)) ∧',
                    f'          ({cfg_n}.atomicRollback = true → c\' = c))',
                ]
                if has_ovf_risks
                else [
                    f'        ∃ c\', evalStepWs {cfg_n} {mod_n} c nowMs ev 0 =',
                    f'          some (FSA_OK, c\', (b.trace.getLast?.map (fun t => Int.ofNat t.rule)).getD (-1)) ∧',
                    f'          StateRel numVars c\' b.after ∧',
                    f'          Admitted Approved.model Approved.declaredStates Approved.declaredTimers b.after',
                ]
            ),
            f'      | .error Fault.uncovered =>',
            f'        evalStepWs {cfg_n} {mod_n} c nowMs ev 0 =',
            f'          some (-FSA_ERR_UNCOVERED, if {cfg_n}.atomicRollback then c else {{ c with nowMs := nowMs }}, -1)',
            f'      | .error _ => False) := by',
        ])
        lines.extend(_unpack_hinv_lines('  '))
        lines.extend([
            f'  have hst_mem := hadm.state',
            f'  have hst_lt : s.state < {num_states} := by',
            f'    simp only [Approved.declaredStates, List.mem_cons, List.not_mem_nil, or_false] at hst_mem',
            f'    omega',
            f'  have hnotlt : ¬ nowMs < s.now := by omega',
            f'  have hadv := advance_no_timers_eq Approved.model s nowMs hrel.2.2.1 hle',
            f'  have hnext : FormalSpecAgent.TypedMachine.nextTimer {{ s with now := nowMs }} = none := by',
            f'    simp [FormalSpecAgent.TypedMachine.nextTimer, hrel.2.2.1]',
            hvs_unpack,
            f'  rcases hev with rfl | ⟨he0, he_mem⟩',
            f'  · simp only [show (-1 : Int) < 0 by decide, ↓reduceIte]',
            f'    have hinv_now : invariantsHold Approved.model {{ s with now := nowMs }} = true := by',
            f'      simpa [invariantsHold, Approved.model, {ir_simp_prefix}FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedIR.equalValue, decide_eq_true_eq] using hadm.valid',
            f'    refine ⟨{{ c with nowMs := nowMs }}, {{ after := {{ s with now := nowMs }}, trace := [] }}, ?_, ?_, ?_, ?_⟩',
            f'    ·',
        ])
        lines.extend(_emit_ir_tick_inv_check('      ', cfg_n, mod_n, parsed_mode))
        lines.extend([
            f'    · unfold tick',
            f'      rw [hadv]',
            f'      simp [hinv_now]',
            f'    · exact ⟨hrel.1, rfl, hrel.2.2.1, hni64, fun i hi => hrel.2.2.2.2 i hi⟩',
            f'    · exact ⟨hinv_now, hadm.state, hadm.timers, by simp [FormalSpecAgent.TimerRank.WellTimed, hrel.2.2.1]⟩',
            f'  · have hnotneg : ¬ ev < 0 := by omega',
            f'    simp only [hnotneg, ↓reduceIte]',
            f'    have h_en_lt : ev.toNat < {num_events} := by',
            f'      simp only [Approved.model, List.mem_cons, List.not_mem_nil, or_false] at he_mem',
            f'      omega',
            f'    unfold dispatch',
            f'    simp only [he_mem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]',
            f'    rw [hadv]',
            f'    dsimp only',
            f'    unfold FormalSpecAgent.TypedMachine.external',
            f'    simp only [he_mem, decide_true, Bool.not_true, Bool.false_eq_true, show ¬ nowMs < nowMs by omega, hnext, ↓reduceIte]',
        ])
        for si in range(num_states):
            ind_s = '    '
            lines.append(f'{ind_s}by_cases hsi{si} : s.state = {si}')
            lines.append(f'{ind_s}·')
            for ei in range(num_events):
                ind_e = '      '
                lines.append(f'{ind_e}by_cases hei{ei} : ev.toNat = {ei}')
                lines.append(f'{ind_e}· have h_ev_eq : ev = {ei} := by omega')
                lines.append(f'{ind_e}  subst h_ev_eq')
                lines.append(f'{ind_e}  simp only [show Int.toNat {ei} = {ei} by decide]')
                matching = rule_lookup.get((si, ei), [])
                if not matching:
                    lines.extend([
                        f'{ind_e}  have h_en_empty : FormalSpecAgent.TypedMachine.enabled Approved.model {{ s with now := nowMs }} {ei} zeroValues = [] := by',
                        f'{ind_e}    unfold FormalSpecAgent.TypedMachine.enabled',
                        f'{ind_e}    simp only [Approved.model, List.filter_cons, List.filter_nil, hsi{si}, {ir_simp_prefix}beq_self_eq_true, Bool.true_and, Bool.false_and]',
                        f'{ind_e}    simp [FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, {ir_simp_prefix}beq_iff_eq]',
                        f'{ind_e}  simp only [FormalSpecAgent.TypedMachine.fire, h_en_empty]',
                    ])
                    lines.extend(_c_step_uncovered_lines(f'{ind_e}  ', cfg_n, mod_n, parsed_mode, si, ei))
                else:
                    def _emit_ok_fire(cur_ind: str, ri: int, all_hgs: list[str]) -> None:
                        rule_def = rules[ri]
                        post_c = _ir_post_cmachine(rule_def)
                        hg_rw = (', ' + ', '.join(all_hgs)) if all_hgs else ''
                        var_assign_lines = []
                        for vi in range(num_vars):
                            var_assign_lines.append(f'{cur_ind}  by_cases hvi{vi} : i = {vi}')
                            var_assign_lines.append(f'{cur_ind}  · subst hvi{vi}; simp [setCVar, FormalSpecAgent.TypedMachine.setValue, inI64, Int64Min, Int64Max{hvs_all_suffix}]; try (unfold inI64 Int64Min Int64Max at *; omega)')
                        var_assign_lines.append(f'{cur_ind}  omega')
                        lines.extend([
                            f'{cur_ind}have h_en : FormalSpecAgent.TypedMachine.enabled Approved.model {{ s with now := nowMs }} {ei} zeroValues = [Approved.rule_{ri}] := by',
                            f'{cur_ind}  unfold FormalSpecAgent.TypedMachine.enabled',
                            f'{cur_ind}  simp only [Approved.model, List.filter_cons, List.filter_nil, hsi{si}, {ir_simp_prefix}beq_self_eq_true, Bool.true_and, Bool.false_and]',
                            f'{cur_ind}  simp [FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, {ir_simp_prefix}beq_iff_eq, equalValue_int_eq, equalValue_int_ne{hg_rw}]; (try dsimp only [FormalSpecAgent.TypedIR.Value] at *); try (repeat\' (first | apply And.intro | omega | (intro; omega) | (apply decide_eq_true; omega) | (apply decide_eq_false; omega)))',
                            f'{cur_ind}have hfire : FormalSpecAgent.TypedMachine.fire Approved.model {{ s with now := nowMs }} {ei} zeroValues none =',
                            f'{cur_ind}    match FormalSpecAgent.TypedMachine.work Approved.rule_{ri}.actions (FormalSpecAgent.TypedMachine.withoutFiring {{ s with now := nowMs }} none) zeroValues [] with',
                            f'{cur_ind}    | .error f => .error f',
                            f'{cur_ind}    | .ok (snap, emitted) => .ok {{ after := {{ snap with state := Approved.rule_{ri}.target }}, rule := Approved.rule_{ri}.id, event := {ei}, fields := zeroValues, emitted := emitted }} := by',
                            f'{cur_ind}  rw [FormalSpecAgent.TypedMachine.fire, h_en]; dsimp only',
                            f'{cur_ind}  unfold FormalSpecAgent.TypedMachine.runRule FormalSpecAgent.TypedMachine.withoutFiring',
                            f'{cur_ind}  simp [{ir_simp_prefix}FormalSpecAgent.TypedMachine.work, FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, invariantsHold, Approved.model, FormalSpecAgent.TypedMachine.setValue, equalValue_int_eq, decide_eq_true_eq]',
                            f'{cur_ind}  try dsimp only [FormalSpecAgent.TypedIR.Value] at *',
                            f'{cur_ind}  try (first | rfl | (repeat\' (first | apply And.intro | omega | (apply decide_eq_true; omega))) | (split; · rfl; · omega))',
                            f'{cur_ind}rw [hfire]',
                            f'{cur_ind}simp only [{ir_simp_prefix}FormalSpecAgent.TypedMachine.work, FormalSpecAgent.TypedMachine.withoutFiring, FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedMachine.setValue]',
                        ])
                        ovfs = rule_ovf.get(ri, [])
                        def _emit_ok_witness(w_ind: str, wrap_left: bool) -> None:
                            if wrap_left:
                                lines.append(f'{w_ind}left')
                            lines.append(f'{w_ind}refine ⟨{post_c}, ?_, ?_, ?_⟩')
                            lines.append(f'{w_ind}·')
                            lines.extend(_c_step_matching_lines(
                                f'{w_ind}  ', cfg_n, mod_n, parsed_mode, ri, si, ei, post_c,
                                guard_holds=True, has_guard_hyp=False, extra_hg_vars=all_hgs,
                            ))
                            lines.extend([
                                f'{w_ind}· refine ⟨rfl, rfl, hrel.2.2.1, hni64, ?_⟩',
                                f'{w_ind}  intro i hi; unfold numVars at hi',
                                *[ln.replace(cur_ind, w_ind, 1) for ln in var_assign_lines],
                                f'{w_ind}· refine ⟨?_, by simp [Approved.declaredStates], by intro te hte; simp [hrel.2.2.1] at hte, by simp [FormalSpecAgent.TimerRank.WellTimed, hrel.2.2.1]⟩',
                                f'{w_ind}  simp [invariantsHold, Approved.model, {ir_simp_prefix}FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, FormalSpecAgent.TypedMachine.setValue, equalValue_int_eq, decide_eq_true_eq]; try (dsimp only [FormalSpecAgent.TypedIR.Value] at *; repeat\' (first | apply And.intro | omega | (apply decide_eq_true; omega)))',
                            ])
                        if ovfs:
                            oc = ovfs[0]
                            lines.append(f'{cur_ind}by_cases h_no_ovf : inI64 (({oc["lhs_lean"]}) {oc["op_sym"]} ({oc["rhs_lean"]}))')
                            lines.append(f'{cur_ind}· try simp only [setCVar{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}] at h_no_ovf')
                            _emit_ok_witness(f'{cur_ind}  ', wrap_left=True)
                            lines.append(f'{cur_ind}· right')
                            lines.append(f'{cur_ind}  try simp only [setCVar{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}] at h_no_ovf')
                            atomic_rb_mode = int(parsed_mode['build_config']['macros'].get(f'{parsed_mode["module_prefix"].upper()}_ATOMIC_ROLLBACK', 0)) != 0
                            if atomic_rb_mode:
                                lines.append(f'{cur_ind}  refine ⟨c, ?_, fun _ => rfl⟩')
                            lines.extend(_c_step_matching_lines(
                                f'{cur_ind}  ', cfg_n, mod_n, parsed_mode, ri, si, ei, post_c,
                                guard_holds=True, has_guard_hyp=False, extra_hg_vars=all_hgs,
                                overflow_fail=True,
                            ))
                        else:
                            if has_ovf_risks:
                                _emit_ok_witness(cur_ind, wrap_left=True)
                            else:
                                _emit_ok_witness(cur_ind, wrap_left=False)

                    def _emit_matching_chain(cur_ind: str, idx: int, neg_hgs: list[str]) -> None:
                        if idx >= len(matching):
                            hg_rw = (', ' + ', '.join(neg_hgs)) if neg_hgs else ''
                            lines.extend([
                                f'{cur_ind}have h_en_empty : FormalSpecAgent.TypedMachine.enabled Approved.model {{ s with now := nowMs }} {ei} zeroValues = [] := by',
                                f'{cur_ind}  unfold FormalSpecAgent.TypedMachine.enabled',
                                f'{cur_ind}  simp only [Approved.model, List.filter_cons, List.filter_nil, hsi{si}, {ir_simp_prefix}beq_self_eq_true, Bool.true_and, Bool.false_and]',
                                f'{cur_ind}  simp [FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, {ir_simp_prefix}beq_iff_eq, equalValue_int_eq, equalValue_int_ne{hg_rw}]; try omega',
                                f'{cur_ind}simp only [FormalSpecAgent.TypedMachine.fire, h_en_empty]',
                            ])
                            lines.extend(_c_step_uncovered_lines(
                                cur_ind, cfg_n, mod_n, parsed_mode, si, ei, extra_hg_vars=neg_hgs
                            ))
                            return
                        ri = matching[idx]
                        if rules[ri].get('guard') is True:
                            _emit_ok_fire(cur_ind, ri, neg_hgs)
                            return
                        hg_n = f'hg_r{idx}'
                        hg0_n = f'hg0_r{idx}'
                        lines.append(f'{cur_ind}by_cases {hg_n} : FormalSpecAgent.TypedMachine.eval {{ s with now := nowMs }} zeroValues Approved.rule_{ri}.guard = true')
                        lines.append(f'{cur_ind}·')
                        lines.extend(_unpack_hg_lines(f'{cur_ind}  ', ri, hg_n, hg0_n))
                        _emit_ok_fire(f'{cur_ind}  ', ri, [*neg_hgs, hg0_n])
                        lines.append(f'{cur_ind}·')
                        lines.extend(_unpack_hg_lines(f'{cur_ind}  ', ri, hg_n, hg0_n))
                        _emit_matching_chain(f'{cur_ind}  ', idx + 1, [*neg_hgs, hg0_n])

                    _emit_matching_chain(f'{ind_e}  ', 0, [])
            lines.append(f'      omega')
        lines.append('    omega')
        lines.append('')
        _add_thm(t_step_all)

        # 8. Finite multi-step trace refinement
        t_trace = f'multi_step_trace_refines_{tag}'
        lines.extend([
            f'theorem {t_trace} (events : List (Int × Int)) (c : CMachine) (s : Snapshot)',
            f'    (hrel : StateRel numVars c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hok : (events.all (fun p => decide (inI64 p.1) && decide (p.2 = -1 ∨ (0 ≤ p.2 ∧ p.2.toNat ∈ Approved.model.externalEvents)))) = true)',
            f'    (hpw : List.Pairwise (fun a b => a ≤ b) (s.now :: events.map Prod.fst)) :',
            f'    (match irTrace Approved.model s events with',
            *(
                [
                    f'     | .ok (_, sEnd) => (∃ rcs c\', evalTrace {cfg_n} {mod_n} c events = some (rcs, c\') ∧ rcs.all (fun r => r == FSA_OK) = true ∧ StateRel numVars c\' sEnd ∧ Admitted Approved.model Approved.declaredStates Approved.declaredTimers sEnd) ∨ (∃ rcs c\', evalTrace {cfg_n} {mod_n} c events = some (rcs, c\') ∧ rcs.getLast? = some (-FSA_ERR_OVERFLOW))',
                ]
                if has_ovf_risks
                else [
                    f'     | .ok (_, sEnd) => ∃ rcs c\', evalTrace {cfg_n} {mod_n} c events = some (rcs, c\') ∧ rcs.all (fun r => r == FSA_OK) = true ∧ StateRel numVars c\' sEnd ∧ Admitted Approved.model Approved.declaredStates Approved.declaredTimers sEnd',
                ]
            ),
            f'     | .error _ => True) := by',
            f'  induction events generalizing c s with',
            f'  | nil =>',
            f'      exact Or.inl ⟨[], c, rfl, rfl, hrel, hadm⟩' if has_ovf_risks else f'      exact ⟨[], c, rfl, rfl, hrel, hadm⟩',
            f'  | cons hd tl ih =>',
            f'      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok',
            f'      simp only [List.map_cons, List.pairwise_cons] at hpw',
            f'      have hle : s.now ≤ hd.1 := hpw.1 hd.1 (List.mem_cons_self ..)',
            f'      have hst := {t_step_all} c s hd.1 hd.2 hrel hadm hok.1.1 hle hok.1.2',
            f'      by_cases hneg : hd.2 < 0',
            f'      · simp only [hneg, ↓reduceIte] at hst',
            f'        rcases hst with ⟨c1, b, hc1, hir1, hrel1, hadm1⟩',
            f'        have hbnow : b.after.now = hd.1 := dispatch_no_timers_now Approved.model s hd.2 hd.1 hrel.2.2.1 hle b (by simpa [hneg] using hir1)',
            f'        have hpw_tl : List.Pairwise (fun a b => a ≤ b) (b.after.now :: tl.map Prod.fst) := by rw [hbnow]; exact List.pairwise_cons.mpr hpw.2',
            f'        have hrest := ih c1 b.after hrel1 hadm1 hok.2 hpw_tl',
            f'        unfold irTrace',
            f'        simp only [hneg, ↓reduceIte, hir1]',
            f'        cases htl : irTrace Approved.model b.after tl with',
            f'        | error _ => trivial',
            f'        | ok pair =>',
            f'            simp only [htl] at hrest',
            *([] if has_ovf_risks else [f'            rcases hrest with ⟨rcs, cEnd, hct, hrcs, hrelE, hadmE⟩']),
            *(
                [
                    f'            rcases hrest with ⟨rcs, cEnd, hct, hrcs, hrelE, hadmE⟩ | ⟨rcs, cEnd, hct, hlast⟩',
                    f'            · left; refine ⟨FSA_OK :: rcs, cEnd, ?_, ?_, hrelE, hadmE⟩',
                    f'              · unfold evalTrace; simp [hc1, FSA_OK, hct]',
                    f'              · simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, FSA_OK]; exact ⟨trivial, hrcs⟩',
                    f'            · right; refine ⟨FSA_OK :: rcs, cEnd, ?_, ?_⟩',
                    f'              · unfold evalTrace; simp [hc1, FSA_OK, hct]',
                    f'              · cases rcs with | nil => simp at hlast | cons rh rt => simpa using hlast',
                ]
                if has_ovf_risks
                else [
                    f'            refine ⟨FSA_OK :: rcs, cEnd, ?_, ?_, hrelE, hadmE⟩',
                    f'            · unfold evalTrace; simp [hc1, FSA_OK, hct]',
                    f'            · simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, FSA_OK]; exact ⟨trivial, hrcs⟩',
                ]
            ),
            f'      · simp only [hneg, ↓reduceIte] at hst',
            f'        unfold irTrace',
            f'        simp only [hneg, ↓reduceIte]',
            f'        cases hdisp : dispatch Approved.model s hd.2.toNat zeroValues hd.1 with',
            f'        | error f => trivial',
            f'        | ok b =>',
            f'            simp only [hdisp] at hst',
            *(
                [
                    f'            rcases hst with ⟨c1, hc1, hrel1, hadm1⟩ | ⟨c1, hc1, _⟩',
                    f'            · have hbnow : b.after.now = hd.1 := dispatch_no_timers_now Approved.model s hd.2 hd.1 hrel.2.2.1 hle b (by simpa [hneg] using hdisp)',
                    f'              have hpw_tl : List.Pairwise (fun a b => a ≤ b) (b.after.now :: tl.map Prod.fst) := by rw [hbnow]; exact List.pairwise_cons.mpr hpw.2',
                    f'              have hrest := ih c1 b.after hrel1 hadm1 hok.2 hpw_tl',
                    f'              cases htl : irTrace Approved.model b.after tl with',
                    f'              | error _ => simp only [htl] at hrest ⊢',
                    f'              | ok pair =>',
                    f'                  simp only [htl] at hrest ⊢',
                    f'                  rcases hrest with ⟨rcs, cEnd, hct, hrcs, hrelE, hadmE⟩ | ⟨rcs, cEnd, hct, hlast⟩',
                    f'                  · left; refine ⟨FSA_OK :: rcs, cEnd, ?_, ?_, hrelE, hadmE⟩',
                    f'                    · unfold evalTrace; simp [hc1, FSA_OK, hct]',
                    f'                    · simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, FSA_OK]; exact ⟨trivial, hrcs⟩',
                    f'                  · right; refine ⟨FSA_OK :: rcs, cEnd, ?_, ?_⟩',
                    f'                    · unfold evalTrace; simp [hc1, FSA_OK, hct]',
                    f'                    · cases rcs with | nil => simp at hlast | cons rh rt => simpa using hlast',
                    f'            · cases htl : irTrace Approved.model b.after tl with',
                    f'              | error _ => simp only [htl]',
                    f'              | ok pair =>',
                    f'                  simp only [htl]',
                    f'                  right; refine ⟨[-FSA_ERR_OVERFLOW], c1, ?_, rfl⟩',
                    f'                  unfold evalTrace; simp [hc1, FSA_OK, FSA_ERR_OVERFLOW]',
                ]
                if has_ovf_risks
                else [
                    f'            rcases hst with ⟨c1, hc1, hrel1, hadm1⟩',
                    f'            have hbnow : b.after.now = hd.1 := dispatch_no_timers_now Approved.model s hd.2 hd.1 hrel.2.2.1 hle b (by simpa [hneg] using hdisp)',
                    f'            have hpw_tl : List.Pairwise (fun a b => a ≤ b) (b.after.now :: tl.map Prod.fst) := by rw [hbnow]; exact List.pairwise_cons.mpr hpw.2',
                    f'            have hrest := ih c1 b.after hrel1 hadm1 hok.2 hpw_tl',
                    f'            cases htl : irTrace Approved.model b.after tl with',
                    f'            | error _ => simp only [htl] at hrest ⊢',
                    f'            | ok pair =>',
                    f'                simp only [htl] at hrest ⊢',
                    f'                rcases hrest with ⟨rcs, cEnd, hct, hrcs, hrelE, hadmE⟩',
                    f'                refine ⟨FSA_OK :: rcs, cEnd, ?_, ?_, hrelE, hadmE⟩',
                    f'                · unfold evalTrace; simp [hc1, FSA_OK, hct]',
                    f'                · simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, FSA_OK]; exact ⟨trivial, hrcs⟩',
                ]
            ),
            '',
        ])
        _add_thm(t_trace)

    # 9. Per-`*_cert` call-site path-sensitive proofs + `bounds_cert_claim_*`
    if cert_site_records and 'system-fast' in modes:
        parsed_fast = parsed_by_mode['system-fast']
        actions_map = parsed_fast['parsed_bodies']['run_action']['actions']
        tables = parsed_fast['tables']
        rule_aidx = tables['rule_aidx']
        rule_gidx = tables['rule_gidx']
        for rec in cert_site_records:
            aidx = rec['aidx']
            matching_rules = [ri for ri, ra in enumerate(rule_aidx) if ra == aidx]
            if not matching_rules:
                raise TVCheckError(f'cert site {rec["index"]} action {aidx} has no referencing rule')
            stmts = actions_map[aidx]
            cmid_expr = _render_post_assign_cmachine(stmts, rec['stmt_index'], base_var='c')
            lhs_s = _render_c_expr_with_cmid(rec['lhs'], cmid_expr)
            rhs_s = _render_c_expr_with_cmid(rec['rhs'], cmid_expr)
            op_sym = '+' if rec['op'] == 'add' else '-'
            fast_fn = 'fsaAddCertFast' if rec['op'] == 'add' else 'fsaSubCertFast'
            strict_fn = 'fsaAdd' if rec['op'] == 'add' else 'fsaSub'
            eq_thm = 'fsaAddCertFast_eq_fsaAdd' if rec['op'] == 'add' else 'fsaSubCertFast_eq_fsaSub'
            for v in rec['certified_vars']:
                t_bc = f'bounds_cert_claim_{rec["index"]}_{v["slot"]}'
                lo_s = _lean_int(v['lo'])
                hi_s = _lean_int(v['hi'])
                lines.extend([
                    f'theorem {t_bc} (s : Snapshot)',
                    f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s) :',
                    f'    {lo_s} ≤ s.values.integers {v["slot"]} ∧ s.values.integers {v["slot"]} ≤ {hi_s} := by',
                ])
                lines.extend(_unpack_hinv_lines('  '))
                lines.extend(['  omega', ''])
                _add_thm(t_bc)
            for ri in matching_rules:
                rule_def = rules[ri]
                from_st_idx = states.index(rule_def['from'])
                gidx = rule_gidx[ri]
                t_cert = (
                    f'cert_site_{rec["index"]}_safe'
                    if len(matching_rules) == 1
                    else f'cert_site_{rec["index"]}_r{ri}_safe'
                )
                lines.extend([
                    f'theorem {t_cert} (c : CMachine) (s : Snapshot)',
                    f'    (hrel : StateRel numVars c s)',
                    f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
                    f'    (hst : c.state = {from_st_idx})',
                    f'    (hg : evalGuard cfg_fast cModule_fast c FSA_OK {gidx} = some (true, FSA_OK)) :',
                    f'    inI64 ({lhs_s}) ∧ inI64 ({rhs_s}) ∧ inI64 (({lhs_s}) {op_sym} ({rhs_s})) ∧',
                    f'      {fast_fn} ({lhs_s}) ({rhs_s}) FSA_OK = some (({lhs_s}) {op_sym} ({rhs_s}), FSA_OK) ∧',
                    f'      {strict_fn} ({lhs_s}) ({rhs_s}) FSA_OK = (({lhs_s}) {op_sym} ({rhs_s}), FSA_OK) := by',
                ])
                lines.extend(_unpack_hinv_lines('  '))
                lines.extend([
                    hvs_unpack,
                    f'  dsimp only [evalGuard, cModule_fast, evalExpr, FSA_OK] at hg',
                    f'  simp [evalExpr, setCVar, FSA_OK, fsaAdd, fsaSub{hvs_all_suffix}] at hg',
                    f'  have h_l : inI64 ({lhs_s}) := by unfold inI64 Int64Min Int64Max; simp [setCVar{hvs_all_suffix}] at *; try omega',
                    f'  have h_r : inI64 ({rhs_s}) := by unfold inI64 Int64Min Int64Max; simp [setCVar{hvs_all_suffix}] at *; try omega',
                    f'  have h_res : inI64 (({lhs_s}) {op_sym} ({rhs_s})) := by unfold inI64 Int64Min Int64Max; simp [setCVar{hvs_all_suffix}] at *; try omega',
                    f'  exact ⟨h_l, h_r, h_res, ({eq_thm} _ _ h_l h_r h_res).1, ({eq_thm} _ _ h_l h_r h_res).2⟩',
                    '',
                ])
                _add_thm(t_cert)

    # 10. Strict-vs-Fast observational equivalence (reusing decomposed per-mode step proofs!)
    if 'system-fast' in modes and 'system-strict' in modes:
        t_eq = 'strict_fast_obs_equiv'
        fast_rb_eq = int(parsed_by_mode['system-fast']['build_config']['macros'].get(f'{parsed_by_mode["system-fast"]["module_prefix"].upper()}_ATOMIC_ROLLBACK', 0)) != 0
        strict_rb_eq = int(parsed_by_mode['system-strict']['build_config']['macros'].get(f'{parsed_by_mode["system-strict"]["module_prefix"].upper()}_ATOMIC_ROLLBACK', 0)) != 0
        no_ovf_hyps: list[str] = []
        if has_ovf_risks and fast_rb_eq != strict_rb_eq:
            seen_conds: set[str] = set()
            for recs in rule_ovf.values():
                for oc in recs:
                    cond = f'inI64 (({oc["lhs_lean"]}) {oc["op_sym"]} ({oc["rhs_lean"]}))'
                    if cond not in seen_conds:
                        seen_conds.add(cond)
                        no_ovf_hyps.append(f'    (h_no_ovf_{len(no_ovf_hyps)} : {cond})')
        lines.extend([
            f'theorem {t_eq} (c : CMachine) (s : Snapshot) (nowMs ev : Int)',
            f'    (hrel : StateRel numVars c s)',
            f'    (hadm : Admitted Approved.model Approved.declaredStates Approved.declaredTimers s)',
            f'    (hni64 : inI64 nowMs)',
            f'    (hle : s.now ≤ nowMs)',
            f'    (hev : ev = -1 ∨ (0 ≤ ev ∧ ev.toNat ∈ Approved.model.externalEvents))',
            f'    (hdefined : ev < 0 ∨ (∃ b, dispatch Approved.model s ev.toNat zeroValues nowMs = .ok b))',
            *no_ovf_hyps,
            f'    :',
            f'    evalStepWs cfg_fast cModule_fast c nowMs ev 0 = evalStepWs cfg_strict cModule_strict c nowMs ev 0 := by',
        ])
        lines.extend(_unpack_hinv_lines('  '))
        lines.extend([
            hvs_unpack,
            *[f'  try simp only [setCVar{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}] at h_no_ovf_{k}' for k in range(len(no_ovf_hyps))],
            f'  have hnotlt : ¬ nowMs < s.now := by omega',
            f'  rcases hdefined with hneg | ⟨b, hb⟩',
            f'  · rcases hev with rfl | ⟨he0, _⟩',
            f'    · have hf : evalStepWs cfg_fast cModule_fast c nowMs (-1) 0 = some (FSA_OK, {{ c with nowMs := nowMs }}, -1) := by',
        ])
        lines.extend(_emit_ir_tick_inv_check('        ', 'cfg_fast', 'cModule_fast', parsed_by_mode['system-fast']))
        lines.append(f'      have hs : evalStepWs cfg_strict cModule_strict c nowMs (-1) 0 = some (FSA_OK, {{ c with nowMs := nowMs }}, -1) := by')
        lines.extend(_emit_ir_tick_inv_check('        ', 'cfg_strict', 'cModule_strict', parsed_by_mode['system-strict']))
        lines.extend([
            f'      exact hf.trans hs.symm',
            f'    · omega',
            f'  · rcases hev with rfl | ⟨he0, he_mem⟩',
            f'    · have hf : evalStepWs cfg_fast cModule_fast c nowMs (-1) 0 = some (FSA_OK, {{ c with nowMs := nowMs }}, -1) := by',
        ])
        lines.extend(_emit_ir_tick_inv_check('        ', 'cfg_fast', 'cModule_fast', parsed_by_mode['system-fast']))
        lines.append(f'      have hs : evalStepWs cfg_strict cModule_strict c nowMs (-1) 0 = some (FSA_OK, {{ c with nowMs := nowMs }}, -1) := by')
        lines.extend(_emit_ir_tick_inv_check('        ', 'cfg_strict', 'cModule_strict', parsed_by_mode['system-strict']))
        lines.extend([
            f'      exact hf.trans hs.symm',
            f'    · have hst_mem := hadm.state',
            f'      have hst_lt : s.state < {num_states} := by simp only [Approved.declaredStates, List.mem_cons, List.not_mem_nil, or_false] at hst_mem; omega',
            f'      have h_en_lt : ev.toNat < {num_events} := by simp only [Approved.model, List.mem_cons, List.not_mem_nil, or_false] at he_mem; omega',
            f'      have hadv := advance_no_timers_eq Approved.model s nowMs hrel.2.2.1 hle',
            f'      have hnext : FormalSpecAgent.TypedMachine.nextTimer {{ s with now := nowMs }} = none := by simp [FormalSpecAgent.TypedMachine.nextTimer, hrel.2.2.1]',
            f'      unfold dispatch at hb',
            f'      simp only [he_mem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadv] at hb',
            f'      split at hb',
            f'      · contradiction',
            f'      · rename_i tr htr',
            f'        unfold FormalSpecAgent.TypedMachine.external at htr',
            f'        simp only [he_mem, decide_true, Bool.not_true, Bool.false_eq_true, show ¬ nowMs < nowMs by omega, hnext, ↓reduceIte] at htr',
        ])
        for si in range(num_states):
            lines.append(f'        by_cases hsi{si} : s.state = {si}')
            lines.append(f'        ·')
            for ei in range(num_events):
                matching = rule_lookup.get((si, ei), [])
                lines.append(f'          by_cases hei{ei} : ev.toNat = {ei}')
                lines.append(f'          · have h_ev_eq : ev = {ei} := by omega')
                lines.append(f'            subst h_ev_eq')
                lines.append(f'            simp only [show Int.toNat {ei} = {ei} by decide] at htr')
                if not matching:
                    lines.extend([
                        f'            have h_en_empty : FormalSpecAgent.TypedMachine.enabled Approved.model {{ s with now := nowMs }} {ei} zeroValues = [] := by',
                        f'              unfold FormalSpecAgent.TypedMachine.enabled',
                        f'              simp only [Approved.model, List.filter_cons, List.filter_nil, hsi{si}, {ir_simp_prefix}beq_self_eq_true, Bool.true_and, Bool.false_and]',
                        f'              simp [FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, {ir_simp_prefix}beq_iff_eq]',
                        f'            simp [FormalSpecAgent.TypedMachine.fire, h_en_empty] at htr',
                    ])
                else:
                    def _emit_eq_fire(cur_ind: str, ri: int, all_hgs: list[str]) -> None:
                        rule_def = rules[ri]
                        post_c = _ir_post_cmachine(rule_def)
                        ovfs = rule_ovf.get(ri, [])
                        if ovfs:
                            oc = ovfs[0]
                            fast_rb = int(parsed_by_mode['system-fast']['build_config']['macros'].get(f'{parsed_by_mode["system-fast"]["module_prefix"].upper()}_ATOMIC_ROLLBACK', 0)) != 0
                            strict_rb = int(parsed_by_mode['system-strict']['build_config']['macros'].get(f'{parsed_by_mode["system-strict"]["module_prefix"].upper()}_ATOMIC_ROLLBACK', 0)) != 0
                            if fast_rb == strict_rb:
                                lines.append(f'{cur_ind}by_cases h_no_ovf : inI64 (({oc["lhs_lean"]}) {oc["op_sym"]} ({oc["rhs_lean"]}))')
                                lines.append(f'{cur_ind}· try simp only [setCVar{slot_ne_suffix}, ↓reduceIte{hvs_eq_suffix}] at h_no_ovf')
                                lines.append(f'{cur_ind}  have hf : evalStepWs cfg_fast cModule_fast c nowMs {ei} 0 = some (FSA_OK, {post_c}, {ri}) := by')
                                lines.extend(_c_step_matching_lines(
                                    f'{cur_ind}    ', 'cfg_fast', 'cModule_fast', parsed_by_mode['system-fast'],
                                    ri, si, ei, post_c, guard_holds=True, has_guard_hyp=False, extra_hg_vars=all_hgs,
                                ))
                                lines.append(f'{cur_ind}  have hs : evalStepWs cfg_strict cModule_strict c nowMs {ei} 0 = some (FSA_OK, {post_c}, {ri}) := by')
                                lines.extend(_c_step_matching_lines(
                                    f'{cur_ind}    ', 'cfg_strict', 'cModule_strict', parsed_by_mode['system-strict'],
                                    ri, si, ei, post_c, guard_holds=True, has_guard_hyp=False, extra_hg_vars=all_hgs,
                                ))
                                lines.append(f'{cur_ind}  exact hf.trans hs.symm')
                                lines.append(f'{cur_ind}· have hf : evalStepWs cfg_fast cModule_fast c nowMs {ei} 0 = some (-FSA_ERR_OVERFLOW, c, {ri}) := by')
                                lines.extend(_c_step_matching_lines(
                                    f'{cur_ind}    ', 'cfg_fast', 'cModule_fast', parsed_by_mode['system-fast'],
                                    ri, si, ei, post_c, guard_holds=True, has_guard_hyp=False, extra_hg_vars=all_hgs,
                                    overflow_fail=True,
                                ))
                                lines.append(f'{cur_ind}  have hs : evalStepWs cfg_strict cModule_strict c nowMs {ei} 0 = some (-FSA_ERR_OVERFLOW, c, {ri}) := by')
                                lines.extend(_c_step_matching_lines(
                                    f'{cur_ind}    ', 'cfg_strict', 'cModule_strict', parsed_by_mode['system-strict'],
                                    ri, si, ei, post_c, guard_holds=True, has_guard_hyp=False, extra_hg_vars=all_hgs,
                                    overflow_fail=True,
                                ))
                                lines.append(f'{cur_ind}  exact hf.trans hs.symm')
                            else:
                                lines.append(f'{cur_ind}have hf : evalStepWs cfg_fast cModule_fast c nowMs {ei} 0 = some (FSA_OK, {post_c}, {ri}) := by')
                                lines.extend(_c_step_matching_lines(
                                    f'{cur_ind}  ', 'cfg_fast', 'cModule_fast', parsed_by_mode['system-fast'],
                                    ri, si, ei, post_c, guard_holds=True, has_guard_hyp=False, extra_hg_vars=all_hgs,
                                ))
                                lines.append(f'{cur_ind}have hs : evalStepWs cfg_strict cModule_strict c nowMs {ei} 0 = some (FSA_OK, {post_c}, {ri}) := by')
                                lines.extend(_c_step_matching_lines(
                                    f'{cur_ind}  ', 'cfg_strict', 'cModule_strict', parsed_by_mode['system-strict'],
                                    ri, si, ei, post_c, guard_holds=True, has_guard_hyp=False, extra_hg_vars=all_hgs,
                                ))
                                lines.append(f'{cur_ind}exact hf.trans hs.symm')
                        else:
                            lines.append(f'{cur_ind}have hf : evalStepWs cfg_fast cModule_fast c nowMs {ei} 0 = some (FSA_OK, {post_c}, {ri}) := by')
                            lines.extend(_c_step_matching_lines(
                                f'{cur_ind}  ', 'cfg_fast', 'cModule_fast', parsed_by_mode['system-fast'],
                                ri, si, ei, post_c, guard_holds=True, has_guard_hyp=False, extra_hg_vars=all_hgs,
                            ))
                            lines.append(f'{cur_ind}have hs : evalStepWs cfg_strict cModule_strict c nowMs {ei} 0 = some (FSA_OK, {post_c}, {ri}) := by')
                            lines.extend(_c_step_matching_lines(
                                f'{cur_ind}  ', 'cfg_strict', 'cModule_strict', parsed_by_mode['system-strict'],
                                ri, si, ei, post_c, guard_holds=True, has_guard_hyp=False, extra_hg_vars=all_hgs,
                            ))
                            lines.append(f'{cur_ind}exact hf.trans hs.symm')

                    def _emit_eq_chain(cur_ind: str, idx: int, neg_hgs: list[str]) -> None:
                        if idx >= len(matching):
                            hg_rw = (', ' + ', '.join(neg_hgs)) if neg_hgs else ''
                            lines.extend([
                                f'{cur_ind}have h_en_empty : FormalSpecAgent.TypedMachine.enabled Approved.model {{ s with now := nowMs }} {ei} zeroValues = [] := by',
                                f'{cur_ind}  unfold FormalSpecAgent.TypedMachine.enabled',
                                f'{cur_ind}  simp only [Approved.model, List.filter_cons, List.filter_nil, hsi{si}, {ir_simp_prefix}beq_self_eq_true, Bool.true_and, Bool.false_and]',
                                f'{cur_ind}  simp [FormalSpecAgent.TypedMachine.eval, FormalSpecAgent.TypedMachine.context, FormalSpecAgent.TypedIR.eval, FormalSpecAgent.TypedIR.getValue, {ir_simp_prefix}beq_iff_eq, equalValue_int_eq, equalValue_int_ne{hg_rw}]; try omega',
                                f'{cur_ind}simp [FormalSpecAgent.TypedMachine.fire, h_en_empty] at htr',
                            ])
                            return
                        ri = matching[idx]
                        if rules[ri].get('guard') is True:
                            _emit_eq_fire(cur_ind, ri, neg_hgs)
                            return
                        hg_n = f'hg_r{idx}'
                        hg0_n = f'hg0_r{idx}'
                        lines.append(f'{cur_ind}by_cases {hg_n} : FormalSpecAgent.TypedMachine.eval {{ s with now := nowMs }} zeroValues Approved.rule_{ri}.guard = true')
                        lines.append(f'{cur_ind}·')
                        lines.extend(_unpack_hg_lines(f'{cur_ind}  ', ri, hg_n, hg0_n))
                        _emit_eq_fire(f'{cur_ind}  ', ri, [*neg_hgs, hg0_n])
                        lines.append(f'{cur_ind}·')
                        lines.extend(_unpack_hg_lines(f'{cur_ind}  ', ri, hg_n, hg0_n))
                        _emit_eq_chain(f'{cur_ind}  ', idx + 1, [*neg_hgs, hg0_n])

                    _emit_eq_chain('            ', 0, [])
            lines.append('          omega')
        lines.append('        omega')
        lines.append('')
        _add_thm(t_eq)

    lines.append('end TVProof\n')
    return '\n'.join(lines), theorem_names


def _audit_no_sorry(lean_text: str, filename: str) -> None:
    if re.search(r'\bsorry\b', lean_text):
        raise TVCheckError(f'Forbidden sorry in {filename}')
    if re.search(r'^\s*axiom\b', lean_text, re.MULTILINE):
        raise TVCheckError(f'Forbidden axiom in {filename}')


def _parse_axioms(stdout: str, expected: list[str]) -> dict[str, list[str]]:
    parsed: dict[str, list[str]] = {}
    for line in stdout.splitlines():
        s = line.strip()
        m0 = NO_AXIOM_LINE_RE.match(s)
        if m0:
            parsed[m0.group(1)] = []
            continue
        m = AXIOM_LINE_RE.match(s)
        if not m:
            continue
        name, raw = m.group(1), m.group(2).strip()
        axs = [a.strip() for a in raw.split(',') if a.strip()]
        extra = set(axs) - ALLOWED_AXIOMS
        if extra:
            raise TVCheckError(f'Theorem {name} used non-standard axioms: {sorted(extra)}')
        parsed[name] = axs
    for thm in expected:
        full = f'TVProof.{thm}'
        if full not in parsed:
            raise TVCheckError(f'Missing #print axioms output for {full}')
    return parsed


def render_check_summary_md(report: dict[str, Any]) -> str:
    """Render concise human-readable Markdown summary for a `tv-check` report."""
    lines = [
        f'# Translation Validation Summary: `{report["module"]}`',
        '',
        f'- **Status**: `{report["status"]}`',
        f'- **Modes**: {", ".join(f"`{m}`" for m in report["modes"])}',
        f'- **Model SHA-256**: `{report["model_sha256"]}`',
        f'- **C Source SHA-256**: `{report["c_sha256"]}`',
        f'- **Theorems Proved (Lean)**: {len(report["theorems_proved"])}',
        f'- **Certified `*_cert` Sites**: {len(report["cert_sites"])}',
        '',
        '## Proved Theorems',
        '',
        '| Theorem | Axioms |',
        '|---|---|',
    ]
    for thm in report['theorems_proved']:
        axs = report['axioms'].get(f'TVProof.{thm}', [])
        axs_s = ', '.join(f'`{a}`' for a in axs) if axs else 'none'
        lines.append(f'| `{thm}` | {axs_s} |')
    if report['cert_sites']:
        lines.extend([
            '',
            '## Certified Call Sites',
            '',
            '| Site | Line | Op | Action | Certified Variables |',
            '|---:|---:|---|---:|---|',
        ])
        for rec in report['cert_sites']:
            vars_s = ', '.join(
                f'`{v["var"]}` ∈ [{v["lo"]}, {v["hi"]}]' for v in rec['certified_vars']
            )
            lines.append(
                f'| {rec["index"]} | {rec["line"]} | `{rec["op"]}` | {rec["aidx"]} | {vars_s} |'
            )
    if report.get('bounds_cert'):
        lines.extend([
            '',
            f'- **Bounds Cert SHA-256**: `{report["bounds_cert"]["bounds_cert_sha256"]}`',
        ])
    if report.get('resource_bounds'):
        lines.extend([
            '',
            '## Resource / Signed-64-Bit Overflow Boundaries',
            '',
            '| Rule | Variable | Op | Behavior at `INT64_MAX`/`INT64_MIN` |',
            '|---|---|---|---|',
        ])
        for rb in report['resource_bounds']:
            lines.append(
                f'| `{rb["rule_id"]}` | `{rb["target_var"]}` | `{rb["op"]}` | {rb["runtime_behavior_at_bound"]} |'
            )
    if report.get('evidence_buckets'):
        eb = report['evidence_buckets']
        lines.extend([
            '',
            f'- **Evidence Buckets**: `lean_proved={eb["lean_proved"]}`, `external_tool_proved={eb["external_tool_proved"]}`, '
            f'`bounded={eb["bounded"]}`, `contract_dependent={eb["contract_dependent"]}`, '
            f'`unsupported={eb["unsupported"]}`, `failed={eb["failed"]}`, `not_run={eb["not_run"]}`',
        ])
    lines.extend([
        '',
        '## Remaining Assumptions / TCB',
        '',
    ])
    tcb = report.get('tcb_and_assumptions', [])
    if isinstance(tcb, dict):
        for k, v in tcb.items():
            if isinstance(v, list):
                lines.append(f'- **{k}**:')
                for item in v:
                    lines.append(f'  - {item}')
            else:
                lines.append(f'- **{k}**: {v}')
    elif isinstance(tcb, list):
        for item in tcb:
            lines.append(f'- {item}')
    return '\n'.join(lines) + '\n'


def _git_head_best_effort(repo_dir: Path) -> str | None:
    proc = subprocess.run(
        ['git', '-C', str(repo_dir), 'rev-parse', 'HEAD'],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        return proc.stdout.strip()
    return None


def run_tv_check(
    *,
    model_path: Path,
    c_source: Path,
    include_dirs: list[Path],
    config_mode: str,
    lean_bin: str,
    out_dir: Path,
    clang_bin: str = 'clang',
    bounds_cert_path: Path | None = None,
    formal_framework_path: Path | None = None,
    expected_c_sha256: str | None = None,
    expected_model_sha256: str | None = None,
    module_id: str | None = None,
    extra_defines: list[str] | None = None,
    base_oleans_dir: Path | None = None,
) -> dict[str, Any]:
    out_dir = Path(out_dir).resolve()
    if out_dir.exists():
        raise TVCheckError(f'Fresh output directory required: {out_dir}')
    model_p = Path(model_path).resolve()
    c_p = Path(c_source).resolve()
    if not model_p.is_file() or not c_p.is_file():
        raise TVCheckError('Missing model or C source file')

    actual_model_sha = _sha256_file(model_p)
    actual_c_sha = _sha256_file(c_p)
    if expected_model_sha256 and actual_model_sha != expected_model_sha256:
        raise TVCheckError(f'Model SHA-256 mismatch: {actual_model_sha} != {expected_model_sha256}')
    if expected_c_sha256 and actual_c_sha != expected_c_sha256:
        raise TVCheckError(f'C source SHA-256 mismatch: {actual_c_sha} != {expected_c_sha256}')

    model = load(model_p)
    if model.get('timers'):
        from .tv_ext_timed_check import run_ext_timed_tv_check
        return run_ext_timed_tv_check(
            model_path=model_p,
            model=model,
            c_source=c_p,
            include_dirs=include_dirs,
            config_mode=config_mode,
            lean_bin=lean_bin,
            out_dir=out_dir,
            clang_bin=clang_bin,
            bounds_cert_path=bounds_cert_path,
            formal_framework_path=formal_framework_path,
            module_id=module_id,
            extra_defines=extra_defines,
            base_oleans_dir=base_oleans_dir,
        )
    if not model.get('timers') and (model.get('messages') or any(v.get('type') == 'bytes' for v in model.get('variables', {}).values())):
        has_seq32 = any(v.get('type') == 'seq32' for v in model.get('variables', {}).values()) or any(
            ft == 'seq32'
            for ev in model.get('events', {}).values()
            for ft in ev.get('fields', {}).values()
        )
        c_src_txt = c_p.read_text(encoding='utf-8', errors='replace')
        needs_ext_timed = has_seq32 or bool(re.search(
            r'\bfsa_rt_(?:add|sub|mul)_cert\b|\bfsa_seq_|\bfsa_rt_(?:u32be|bvar_append)\b|\bfsa_zero_svars\b|\bfsa_min\b',
            c_src_txt,
        ))
        if needs_ext_timed:
            from .tv_ext_timed_check import run_ext_timed_tv_check
            return run_ext_timed_tv_check(
                model_path=model_p,
                model=model,
                c_source=c_p,
                include_dirs=include_dirs,
                config_mode=config_mode,
                lean_bin=lean_bin,
                out_dir=out_dir,
                clang_bin=clang_bin,
                bounds_cert_path=bounds_cert_path,
                formal_framework_path=formal_framework_path,
                module_id=module_id,
                extra_defines=extra_defines,
                base_oleans_dir=base_oleans_dir,
            )
        from .tv_ext_check import run_ext_bytes_tv_check
        return run_ext_bytes_tv_check(
            model_path=model_p,
            model=model,
            c_source=c_p,
            include_dirs=include_dirs,
            config_mode=config_mode,
            lean_bin=lean_bin,
            out_dir=out_dir,
            clang_bin=clang_bin,
            module_id=module_id,
            extra_defines=extra_defines,
            base_oleans_dir=base_oleans_dir,
        )
    if model.get('timers') or model.get('messages') or any(v.get('type') == 'bytes' for v in model.get('variables', {}).values()):
        raise TVCheckError(f'{model_p.name} is outside current scalar timer-free TV subset')

    modes = ['system-fast', 'system-strict'] if config_mode == 'both' else [config_mode]
    parsed_by_mode: dict[str, dict[str, Any]] = {}
    for mode in modes:
        defs = ['FSA_SYSTEM_MODULE=1', *(extra_defines or [])]
        if mode == 'system-strict':
            defs.append('FSA_STRICT=1')
        parsed_by_mode[mode] = parse_c_module(
            c_p,
            include_dirs=include_dirs,
            defines=defs,
            clang=clang_bin,
            require_scalar_subset=True,
        )

    # Verify runtime header provenance
    ref_mode = modes[0]
    rt_header = None
    for hp in parsed_by_mode[ref_mode]['headers']:
        if Path(hp).name == 'fsa_lib_runtime.h':
            rt_header = Path(hp)
            break
    if rt_header is None:
        raise TVCheckError('Could not locate included fsa_lib_runtime.h in dependency scan')
    rt_defs = parse_runtime_subset_defs(rt_header, include_dirs=include_dirs, clang=clang_bin)

    # Verify bounds-cert whenever cert sites exist or cert was supplied
    cert_meta = None
    cert_site_records: list[dict[str, Any]] = []
    has_certs = bool(parsed_by_mode[ref_mode]['raw_cert_calls'])
    if has_certs and bounds_cert_path is None:
        raise TVCheckError(
            f'{c_p.name} contains {len(parsed_by_mode[ref_mode]["raw_cert_calls"])} fsa_rt_*_cert calls but no --bounds-cert supplied'
        )
    if bounds_cert_path is not None:
        cert_meta, cert_site_records = _verify_bounds_cert(
            Path(bounds_cert_path).resolve(),
            model_p,
            model,
            parsed_by_mode[ref_mode],
            Path(formal_framework_path).resolve() if formal_framework_path else None,
        )

    # Materialize fresh Lean 4 project
    out_dir.mkdir(parents=True)
    base_oleans_p = Path(base_oleans_dir).resolve() if base_oleans_dir is not None else None
    if base_oleans_p is None:
        for mod in (*BASE_LEAN_MODULES, *TV_MODULES):
            shutil.copy2(LEAN_DIR / f'{mod}.lean', out_dir / f'{mod}.lean')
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

    c_artifact_parts = ['import TVCore', '', 'namespace CArtifact', 'open FormalSpecAgent.TVCore', '']
    for mode in modes:
        tag = 'fast' if mode == 'system-fast' else 'strict'
        c_artifact_parts.append(_render_c_module_def(tag, parsed_by_mode[mode]))
    c_artifact_parts.append('end CArtifact\n')
    c_artifact_src = '\n'.join(c_artifact_parts)
    (out_dir / 'CArtifact.lean').write_text(c_artifact_src, encoding='utf-8')

    var_names = list(model.get('variables', {}).keys())
    rule_overflow_conds = _detect_rule_overflow_conds(model, var_names)
    resource_bounds = [
        {
            'rule_index': rec['rule_index'],
            'rule_id': rec['rule_id'],
            'target_var': rec['target_var'],
            'op': rec['op'],
            'interval': rec['interval'],
            'runtime_behavior_at_bound': 'returns -FSA_ERR_OVERFLOW (atomic rollback when ATOMIC_ROLLBACK=1)',
        }
        for recs in rule_overflow_conds.values()
        for rec in recs
    ]
    proof_src, theorem_names = _render_lean_proof_file(
        model=model,
        approved_src=approved_src,
        modes=modes,
        parsed_by_mode=parsed_by_mode,
        cert_site_records=cert_site_records,
        rule_overflow_conds=rule_overflow_conds,
    )
    _audit_no_sorry(proof_src, 'TVProof.lean')
    (out_dir / 'TVProof.lean').write_text(proof_src, encoding='utf-8')

    audit_src = (
        'import TVProof\n'
        + ''.join(f'#print axioms TVProof.{t}\n' for t in theorem_names)
    )
    (out_dir / 'TVAudit.lean').write_text(audit_src, encoding='utf-8')

    env = dict(__import__('os').environ, LEAN_PATH=lean_path_val)
    for mod in modules_to_build:
        proc = subprocess.run(
            [lean_bin, '-o', f'{mod}.olean', f'{mod}.lean'],
            cwd=out_dir,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        if proc.returncode != 0:
            raise TVCheckError(
                f'Lean check failed in {mod}.lean (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}'
            )

    aud_proc = subprocess.run(
        [lean_bin, 'TVAudit.lean'],
        cwd=out_dir,
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    if aud_proc.returncode != 0:
        raise TVCheckError(f'TVAudit failed:\n{aud_proc.stdout}\n{aud_proc.stderr}')
    axioms = _parse_axioms(aud_proc.stdout, theorem_names)

    rt_helpers_count = len(rt_defs.get('functions', rt_defs)) if isinstance(rt_defs, dict) else 0
    evidence_buckets = {
        'lean_proved': len(theorem_names),
        'lean_proved_cert_sites': len(cert_site_records),
        'external_tool_proved': 0,
        'bounded': 0,
        'contract_dependent': rt_helpers_count,
        'unsupported': 0,
        'failed': 0,
        'not_run': 0,
    }
    report = {
        'schema': SCHEMA,
        'status': 'lean_proved',
        'git_commit': _git_head_best_effort(HERE.parent),
        'module': module_id or model_p.stem,
        'model_file': str(model_p),
        'model_sha256': actual_model_sha,
        'c_source': str(c_p),
        'c_sha256': actual_c_sha,
        'runtime_header': rt_defs,
        'bounds_cert': cert_meta,
        'cert_sites': cert_site_records,
        'resource_bounds': resource_bounds,
        'modes': modes,
        'theorems_proved': theorem_names,
        'evidence_buckets': evidence_buckets,
        'axioms': axioms,
        'provenance': {m: parsed_by_mode[m]['build_config'] for m in modes},
        'headers': parsed_by_mode[ref_mode]['headers'],
        'function_index': parsed_by_mode[ref_mode]['function_index'],
        'tcb_and_assumptions': TCB_AND_ASSUMPTIONS,
    }
    (out_dir / 'tv-report.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    (out_dir / 'tv-summary.md').write_text(render_check_summary_md(report), encoding='utf-8')
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--model', type=Path, required=True)
    parser.add_argument('--c-source', type=Path, required=True)
    parser.add_argument('--include-dir', '-I', action='append', type=Path, default=[])
    parser.add_argument('--config-mode', choices=('system-fast', 'system-strict', 'both'), default='both')
    parser.add_argument('--bounds-cert', type=Path, default=None)
    parser.add_argument('--formal-framework', type=Path, default=None)
    parser.add_argument('--expected-c-sha256', default=None)
    parser.add_argument('--expected-model-sha256', default=None)
    parser.add_argument('--module-id', default=None)
    parser.add_argument('--define', '-D', action='append', default=[])
    parser.add_argument('--base-oleans', type=Path, default=None)
    parser.add_argument('--clang', default='clang')
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        rep = run_tv_check(
            model_path=args.model,
            c_source=args.c_source,
            include_dirs=args.include_dir or [args.c_source.parent],
            config_mode=args.config_mode,
            lean_bin=args.lean,
            out_dir=args.out,
            clang_bin=args.clang,
            bounds_cert_path=args.bounds_cert,
            formal_framework_path=args.formal_framework,
            expected_c_sha256=args.expected_c_sha256,
            expected_model_sha256=args.expected_model_sha256,
            module_id=args.module_id,
            extra_defines=args.define,
            base_oleans_dir=args.base_oleans,
        )
        print(json.dumps({
            'schema': rep['schema'],
            'status': rep['status'],
            'module': rep['module'],
            'modes': rep['modes'],
            'theorems_count': len(rep['theorems_proved']),
            'cert_sites': len(rep['cert_sites']),
            'report': str(Path(args.out).resolve() / 'tv-report.json'),
        }))
        return 0
    except (TVCheckError, TVFrontendError, ValueError, OSError, subprocess.TimeoutExpired) as exc:
        print(json.dumps({'schema': SCHEMA, 'status': 'rejected', 'reason': str(exc)}), file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
