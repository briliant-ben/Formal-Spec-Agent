"""Stage 2 Static Resource, Arena, Copy-Budget, and Complexity Verifier for `fsa-nfr-v1`."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import sys
from typing import Any

from .codegen_lib import _expr_int_bounds, _fold_eval_const, _match_bvar_append, _raw_concat_leaves
from .nfr_spec import (
    _flatten_and,
    check_stage1_params,
    load_effective_modules,
    load_nfr_spec,
)

HERE = Path(__file__).resolve().parent


def _extract_guard_len_caps(guard: Any) -> dict[str, int]:
    """Extract upper bounds on `bytes_len(event_field)` implied by a rule guard."""
    caps: dict[str, int] = {}
    for clause in _flatten_and(guard):
        if not (isinstance(clause, dict) and 'op' in clause and len(clause['args']) == 2):
            continue
        op = clause['op']
        a, b = clause['args']
        if op not in ('le', 'eq'):
            continue
        if isinstance(a, dict) and a.get('op') == 'bytes_len' and type(b) is int:
            inner = a['args'][0]
            if isinstance(inner, dict) and set(inner) == {'event'}:
                fn = inner['event']
                caps[fn] = min(caps[fn], b) if fn in caps else b
        elif type(a) is int and isinstance(b, dict) and b.get('op') == 'bytes_len' and op in ('ge', 'eq'):
            inner = b['args'][0]
            if isinstance(inner, dict) and set(inner) == {'event'}:
                fn = inner['event']
                caps[fn] = min(caps[fn], a) if fn in caps else a
    return caps


def _extract_guard_param_caps(guard: Any) -> dict[str, list[str]]:
    """Extract `bytes_len(var) <= param` or `bytes_len(var) + ... <= param` guards."""
    res: dict[str, list[str]] = defaultdict(list)

    def collect_vars(expr: Any) -> list[str]:
        if isinstance(expr, dict):
            if expr.get('op') == 'bytes_len':
                a0 = expr['args'][0]
                if isinstance(a0, dict) and set(a0) == {'var'}:
                    return [a0['var']]
            if expr.get('op') == 'add':
                return collect_vars(expr['args'][0]) + collect_vars(expr['args'][1])
        return []

    for clause in _flatten_and(guard):
        if not (isinstance(clause, dict) and clause.get('op') == 'le' and len(clause['args']) == 2):
            continue
        lhs, rhs = clause['args']
        if isinstance(rhs, dict) and set(rhs) == {'var'}:
            pvar = rhs['var']
            for bvar in collect_vars(lhs):
                if pvar not in res[bvar]:
                    res[bvar].append(pvar)
    return res


def _expr_max_count_upper(expr: Any, int_var_bounds: dict[str, tuple[int, int]] | None) -> int | None:
    """Return a sound finite upper bound on integer `expr` (supporting one-sided `min`)."""
    b = _expr_int_bounds(expr, int_var_bounds)
    if b is not None:
        return int(b[1])
    if isinstance(expr, dict):
        op = expr.get('op')
        args = expr.get('args', [])
        if op == 'min' and len(args) == 2:
            u0 = _expr_max_count_upper(args[0], int_var_bounds)
            u1 = _expr_max_count_upper(args[1], int_var_bounds)
            if u0 is not None and u1 is not None:
                return min(u0, u1)
            return u0 if u0 is not None else u1
        if op == 'ite' and len(args) == 3:
            u1 = _expr_max_count_upper(args[1], int_var_bounds)
            u2 = _expr_max_count_upper(args[2], int_var_bounds)
            if u1 is not None and u2 is not None:
                return max(u1, u2)
    return None


def _expr_max_byte_len(
    expr: Any,
    bvar_caps: dict[str, int],
    guard_ev_caps: dict[str, int],
    byte_cap: int,
    int_var_bounds: dict[str, tuple[int, int]] | None = None,
    wire_ev_cap: int | None = None,
) -> int:
    """Compute a sound conservative upper bound on the byte length of `expr`."""
    if not isinstance(expr, dict):
        return 0
    if set(expr) == {'bytes'}:
        return len(expr['bytes'])
    if set(expr) == {'var'}:
        v = expr['var']
        return int(bvar_caps.get(v, byte_cap))
    if set(expr) == {'event'}:
        fn = expr['event']
        if fn in guard_ev_caps:
            return int(guard_ev_caps[fn])
        if wire_ev_cap is not None and fn in ('data', 'payload', 'frame'):
            return min(byte_cap, int(wire_ev_cap))
        return byte_cap
    op = expr.get('op')
    args = expr.get('args', [])
    if op == 'bytes_pack8_mod':
        return 1
    if op == 'bytes_pack16be_mod':
        return 2
    if op == 'bytes_pack32be_mod':
        return 4
    if op == 'bytes_slice':
        base, _, count = args
        base_max = _expr_max_byte_len(
            base, bvar_caps, guard_ev_caps, byte_cap, int_var_bounds, wire_ev_cap
        )
        cnt_hi = _expr_max_count_upper(count, int_var_bounds)
        if cnt_hi is not None and cnt_hi >= 0:
            return min(base_max, cnt_hi)
        return base_max
    if op == 'bytes_concat':
        s = sum(
            _expr_max_byte_len(a, bvar_caps, guard_ev_caps, byte_cap, int_var_bounds, wire_ev_cap)
            for a in args
        )
        return min(s, byte_cap)
    if op == 'ite':
        tlen = _expr_max_byte_len(
            args[1], bvar_caps, guard_ev_caps, byte_cap, int_var_bounds, wire_ev_cap
        )
        flen = _expr_max_byte_len(
            args[2], bvar_caps, guard_ev_caps, byte_cap, int_var_bounds, wire_ev_cap
        )
        return max(tlen, flen)
    return byte_cap


def _mp_int_var_bounds(mp: dict) -> dict[str, tuple[int, int]]:
    out = {}
    for vn, b in mp['bounds']['int_bounds'].items():
        if b.get('lo') is not None and b.get('hi') is not None:
            out[vn] = (int(b['lo']), int(b['hi']))
    return out


def _check_byte_var_caps(modules: dict, nfr: dict) -> dict:
    """Verify every declared `byte_var_caps` has a matching Lean/param/assignment proof."""
    controls = nfr.get('codegen_controls', {})
    contracts = nfr.get('static_contracts', {})
    strict_check = bool(contracts.get('prove_byte_var_caps_from_lean', True))
    waived = contracts.get('waived_bvar_caps', {})
    params = nfr.get('params', {})

    errors = []
    verified = []
    waived_records = []
    # Fixed-point pass for modules with assignment-bounded scratch vars (e.g. `_t_*`)
    for mid, mp in modules.items():
        if not mp['enabled']:
            continue
        model = mp['model']
        caps = mp['byte_var_caps']
        bl_bounds = mp['bounds']['byte_len_bounds']
        int_bounds = mp['bounds']['int_bounds']
        bcap = mp['byte_cap']

        # Collect parametric guards on non-shrinking writes (e.g., TCP.SEND_* `<= cfg_snd_buf_max`)
        write_guards: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for rule in model.get('transitions', []):
            g_ev_caps = _extract_guard_len_caps(rule['guard'])
            g_param_caps = _extract_guard_param_caps(rule['guard'])
            for act in rule.get('actions', []):
                if 'set' not in act:
                    continue
                target = act['set']['var']
                if target not in model['variables'] or model['variables'][target]['type'] != 'bytes':
                    continue
                write_guards[target].append({
                    'rule_id': rule['id'],
                    'value': act['set']['value'],
                    'guard_ev_caps': g_ev_caps,
                    'guard_params': g_param_caps.get(target, []),
                })

        # Seed known caps for assignment bounding from invariant-proven variables
        known_caps: dict[str, int] = {}
        for v, spec in model['variables'].items():
            if spec['type'] != 'bytes':
                continue
            b = bl_bounds.get(v)
            if b and b['max'] is not None:
                known_caps[v] = min(int(b['max']), int(caps.get(v, bcap)))
            elif v in caps:
                known_caps[v] = int(caps[v])

        for vname, cap in sorted(caps.items()):
            if cap > bcap:
                errors.append(
                    f'{mid}.{vname}: byte_var_cap={cap} exceeds module byte_cap={bcap}'
                )
                continue
            b = bl_bounds.get(vname, {'min': None, 'max': None, 'param_max': [], 'invariants': []})
            inv_max = b.get('max')
            if inv_max is not None and inv_max <= cap:
                verified.append({
                    'module': mid,
                    'var': vname,
                    'cap': cap,
                    'mode': 'proven_by_invariant',
                    'bound': inv_max,
                    'invariants': b['invariants'],
                })
                continue

            # Parametric invariant / guarded parameter bound (e.g. `snd_buf`: TCP.BUFS <= 32768, guard <= cfg_snd_buf_max)
            param_matched = False
            for pvar in b.get('param_max', []):
                fq = f'{mid}.{pvar}'
                if fq in params:
                    pval = int(params[fq])
                    if pval > cap:
                        errors.append(
                            f'{mid}.{vname}: param {fq}={pval} exceeds byte_var_cap={cap}'
                        )
                    else:
                        verified.append({
                            'module': mid,
                            'var': vname,
                            'cap': cap,
                            'mode': 'proven_by_parametric_invariant',
                            'param': fq,
                            'param_val': pval,
                            'invariants': b['invariants'],
                        })
                    param_matched = True
                    break
            if param_matched:
                continue

            # Check if every growing write (like `bytes_slice(bytes_concat(v, ev.data), 0, K)`) is guarded by a param <= cap
            writes = write_guards.get(vname, [])
            if writes and inv_max is not None:
                # Candidate parameter: all writes that don't statically fit `<= cap` must share a `<= pvar` guard
                all_writes_safe = True
                used_param = None
                for w in writes:
                    est = _expr_max_byte_len(w['value'], known_caps, w['guard_ev_caps'], bcap)
                    if est <= cap:
                        continue
                    gp = [p for p in w['guard_params'] if f'{mid}.{p}' in params and int(params[f'{mid}.{p}']) <= cap]
                    if gp:
                        used_param = gp[0]
                    else:
                        all_writes_safe = False
                        break
                if all_writes_safe and used_param:
                    fq = f'{mid}.{used_param}'
                    pb = int_bounds.get(used_param, {})
                    verified.append({
                        'module': mid,
                        'var': vname,
                        'cap': cap,
                        'mode': 'proven_by_parametric_guard_and_invariant',
                        'param': fq,
                        'param_val': int(params[fq]),
                        'invariant_envelope': inv_max,
                        'param_invariants': pb.get('invariants', []),
                    })
                    continue

            # Assignment-bound proof (all writes statically <= cap, e.g. `src_ip <= 4`, `_t_mask <= 4`)
            init_len = len(model['variables'][vname]['initial'])
            worst_assign = init_len
            for w in writes:
                worst_assign = max(
                    worst_assign,
                    _expr_max_byte_len(w['value'], known_caps, w['guard_ev_caps'], bcap),
                )
            if worst_assign <= cap:
                verified.append({
                    'module': mid,
                    'var': vname,
                    'cap': cap,
                    'mode': 'proven_by_assignment_bound',
                    'bound': worst_assign,
                })
                continue

            if strict_check:
                fq = f'{mid}.{vname}'
                if fq in waived:
                    waived_records.append({'var': fq, 'cap': cap, 'inv_max': inv_max, 'reason': waived[fq]})
                    continue
                errors.append(
                    f'{mid}.{vname}: byte_var_cap={cap} lacks Lean length/parametric/assignment bound '
                    f'(inv_max={inv_max}, worst_assign={worst_assign})'
                )

    # Zero-dynamic-alloc runtime verification
    zero_dyn = bool(contracts.get('zero_dynamic_alloc', True))
    if zero_dyn:
        rt_txt = (HERE / 'codegen_lib_runtime.h').read_text(encoding='utf-8')
        for bad_call in ('malloc(', 'calloc(', 'realloc(', 'free('):
            if bad_call in rt_txt:
                errors.append(f'codegen_lib_runtime.h violates zero_dynamic_alloc via {bad_call}')

    return {
        'status': 'pass' if not errors else 'fail',
        'verified_caps_count': len(verified),
        'verified_caps': verified,
        'waived_caps': waived_records,
        'errors': errors,
    }


def _check_symbolic_ram(recipe: dict, modules: dict, bus_cfg: dict, nfr: dict) -> dict:
    """Compute closed-form symbolic static RAM estimate and compare against budget."""
    contracts = nfr.get('static_contracts', {})
    max_ram = int(contracts['max_system_ram_bytes'])

    per_mod = {}
    mod_total = 0
    max_mod_struct = 0
    max_msg_fields = 1
    for mid, mp in modules.items():
        model = mp['model']
        for ms in model.get('messages', {}).values():
            max_msg_fields = max(max_msg_fields, len(ms.get('fields', {})))
        if not mp['enabled']:
            continue
        nsv = sum(1 for v in model['variables'].values() if v['type'] != 'bytes')
        bvars = [n for n, v in model['variables'].items() if v['type'] == 'bytes']
        bpool = sum(int(mp['byte_var_caps'].get(n, mp['byte_cap'])) for n in bvars)
        ntimers = len(model.get('timers', {}))
        # Align each machine struct to 8B: state/active + timer_due + scalar v[] + blen[] + bpool[]
        raw_inst = 32 + (ntimers * 16) + (nsv * 8) + (len(bvars) * 2) + bpool + 16
        inst_aligned = ((raw_inst + 7) // 8) * 8
        total_m = inst_aligned * mp['capacity'] + 8  # evict counter + pad
        max_mod_struct = max(max_mod_struct, inst_aligned)
        per_mod[mid] = {'capacity': mp['capacity'], 'per_instance_bytes': inst_aligned, 'total_bytes': total_m}
        mod_total += total_m

    bus_item_bytes = 24 + max_msg_fields * 24
    bus_bytes = bus_cfg['bus_queue_cap'] * bus_item_bytes + bus_cfg['bus_pool_bytes']
    shared_arena = bus_cfg['shared_arena_cap']
    fixed_sys = 256
    est_ram = mod_total + bus_bytes + shared_arena + max_mod_struct + fixed_sys

    errors = []
    if est_ram > max_ram:
        errors.append(f'Symbolic static RAM estimate {est_ram} B exceeds budget {max_ram} B')

    return {
        'status': 'pass' if not errors else 'fail',
        'estimated_system_ram_bytes': est_ram,
        'max_system_ram_bytes': max_ram,
        'modules_ram_bytes': mod_total,
        'bus_bytes': bus_bytes,
        'shared_arena_bytes': shared_arena,
        'shared_saved_union_bytes': max_mod_struct,
        'per_module': per_mod,
        'errors': errors,
    }


def _expr_arena_bytes(
    expr: Any,
    bvar_caps: dict[str, int],
    guard_ev_caps: dict[str, int],
    byte_cap: int,
    headroom: int,
    int_var_bounds: dict[str, tuple[int, int]] | None = None,
    wire_ev_cap: int | None = None,
    headroom_min: int = 20,
) -> int:
    """Estimate transient arena bytes consumed evaluating `expr`."""
    if not isinstance(expr, dict) or 'op' not in expr:
        return 0
    op = expr['op']
    args = expr.get('args', [])
    if op == 'bytes_concat':
        leaves = _raw_concat_leaves(expr)
        child_cost = 0
        total_out = 0
        for lf in leaves:
            if isinstance(lf, dict) and lf.get('op') in (
                'bytes_pack8_mod', 'bytes_pack16be_mod', 'bytes_pack32be_mod'
            ):
                pw = {'bytes_pack8_mod': 1, 'bytes_pack16be_mod': 2, 'bytes_pack32be_mod': 4}[lf['op']]
                total_out += pw
            else:
                child_cost += _expr_arena_bytes(
                    lf, bvar_caps, guard_ev_caps, byte_cap, headroom, int_var_bounds, wire_ev_cap, headroom_min
                )
                total_out += _expr_max_byte_len(
                    lf, bvar_caps, guard_ev_caps, byte_cap, int_var_bounds, wire_ev_cap
                )
        total_out = min(total_out, byte_cap)
        hr_add = headroom if total_out >= headroom_min else 0
        return child_cost + total_out + hr_add
    if op in ('bytes_pack8_mod', 'bytes_pack16be_mod', 'bytes_pack32be_mod'):
        return {'bytes_pack8_mod': 1, 'bytes_pack16be_mod': 2, 'bytes_pack32be_mod': 4}[op]
    if op == 'bytes_internet_checksum16':
        a0 = args[0]
        if isinstance(a0, dict) and a0.get('op') == 'bytes_concat':
            cost = 0
            for lf in _raw_concat_leaves(a0):
                if not (isinstance(lf, dict) and lf.get('op') in (
                    'bytes_pack8_mod', 'bytes_pack16be_mod', 'bytes_pack32be_mod'
                )):
                    cost += _expr_arena_bytes(
                        lf, bvar_caps, guard_ev_caps, byte_cap, headroom, int_var_bounds, wire_ev_cap, headroom_min
                    )
            return cost
    if op == 'ite':
        c0 = _expr_arena_bytes(
            args[0], bvar_caps, guard_ev_caps, byte_cap, headroom, int_var_bounds, wire_ev_cap, headroom_min
        )
        b1 = _expr_arena_bytes(
            args[1], bvar_caps, guard_ev_caps, byte_cap, headroom, int_var_bounds, wire_ev_cap, headroom_min
        )
        b2 = _expr_arena_bytes(
            args[2], bvar_caps, guard_ev_caps, byte_cap, headroom, int_var_bounds, wire_ev_cap, headroom_min
        )
        return c0 + max(b1, b2)
    return sum(
        _expr_arena_bytes(a, bvar_caps, guard_ev_caps, byte_cap, headroom, int_var_bounds, wire_ev_cap, headroom_min)
        for a in args
    )


def _rule_peak_arena(mp: dict, rule: dict, headroom: int, wire_ev_cap: int | None = None) -> int:
    model = mp['model']
    bcap = mp['byte_cap']
    bvar_caps = {n: int(mp['byte_var_caps'].get(n, bcap)) for n, v in model['variables'].items() if v['type'] == 'bytes'}
    ivbounds = _mp_int_var_bounds(mp)
    guard_ev_caps = _extract_guard_len_caps(rule['guard'])
    guard_cost = _expr_arena_bytes(rule['guard'], bvar_caps, guard_ev_caps, bcap, headroom, ivbounds, wire_ev_cap)
    # Guard evaluation rewinds arena when guard completes; action allocations persist across the rule
    act_cost = 0
    for act in rule.get('actions', []):
        k, p = next(iter(act.items()))
        if k == 'set':
            name = p['var']
            app = _match_bvar_append(p['value'], name, bcap) if name in bvar_caps else None
            if app is not None:
                cond_node, rhs_node, _ = app
                if cond_node is not None:
                    act_cost += _expr_arena_bytes(cond_node, bvar_caps, guard_ev_caps, bcap, headroom, ivbounds, wire_ev_cap)
                act_cost += _expr_arena_bytes(rhs_node, bvar_caps, guard_ev_caps, bcap, headroom, ivbounds, wire_ev_cap)
            else:
                act_cost += _expr_arena_bytes(p['value'], bvar_caps, guard_ev_caps, bcap, headroom, ivbounds, wire_ev_cap)
        elif k in ('emit', 'emit_if'):
            if k == 'emit_if':
                act_cost += _expr_arena_bytes(p['when'], bvar_caps, guard_ev_caps, bcap, headroom, ivbounds, wire_ev_cap)
            for fv in p.get('fields', {}).values():
                act_cost += _expr_arena_bytes(fv, bvar_caps, guard_ev_caps, bcap, headroom, ivbounds, wire_ev_cap)
        elif k in ('arm', 'arm_if'):
            if k == 'arm_if':
                act_cost += _expr_arena_bytes(p['when'], bvar_caps, guard_ev_caps, bcap, headroom, ivbounds, wire_ev_cap)
            act_cost += _expr_arena_bytes(p['delay_ms'], bvar_caps, guard_ev_caps, bcap, headroom, ivbounds, wire_ev_cap)
        elif k == 'cancel_if':
            act_cost += _expr_arena_bytes(p['when'], bvar_caps, guard_ev_caps, bcap, headroom, ivbounds, wire_ev_cap)
    return max(guard_cost, act_cost)


def _check_arena_cap(modules: dict, bus_cfg: dict, nfr: dict) -> dict:
    """Verify per-rule worst-case arena allocation <= module `arena_cap` & `shared_arena_cap`."""
    controls = nfr.get('codegen_controls', {})
    contracts = nfr.get('static_contracts', {})
    headroom = int(controls.get('concat_headroom_bytes', 64))
    enforce = bool(contracts.get('prove_arena_cap_sufficient', True))
    wire_ev_cap = contracts.get('assumptions', {}).get('max_wire_segment_bytes')
    shared_cap = bus_cfg['shared_arena_cap']

    errors = []
    peaks = {}
    for mid, mp in modules.items():
        if not mp['enabled']:
            continue
        worst_val = 0
        worst_rule = None
        for rule in mp['model'].get('transitions', []):
            pk = _rule_peak_arena(mp, rule, headroom, wire_ev_cap=wire_ev_cap)
            if pk > worst_val:
                worst_val = pk
                worst_rule = rule['id']
        cap = mp['arena_cap']
        peaks[mid] = {
            'worst_rule': worst_rule,
            'worst_bytes': worst_val,
            'arena_cap': cap,
            'shared_arena_cap': shared_cap,
        }
        if enforce and (worst_val > cap or worst_val > shared_cap):
            errors.append(
                f'{mid} ({worst_rule}): worst-case transient arena {worst_val} B exceeds '
                f'min(arena_cap={cap}, shared_arena_cap={shared_cap})'
            )

    return {
        'status': 'pass' if not errors else 'fail',
        'per_module': peaks,
        'errors': errors,
    }


def _route_targets(rval: Any) -> list[dict]:
    return rval if isinstance(rval, list) else [rval]


def _check_hot_paths(recipe: dict, modules: dict, bus_cfg: dict, nfr: dict) -> dict:
    """Verify zero-copy headroom prepend, arena handoff, and direct output on hot paths."""
    controls = nfr.get('codegen_controls', {})
    contracts = nfr.get('static_contracts', {})
    headroom = int(controls.get('concat_headroom_bytes', 64))
    routes = recipe.get('routes', {})
    hot_paths = contracts.get('hot_paths', [])

    errors = []
    path_reports = []
    for hp in hot_paths:
        hp_id = hp['id']
        hops = hp['route']
        max_copies = int(hp.get('max_full_packet_copies', 1))
        req_prepend = bool(hp.get('require_headroom_prepend', False))
        req_direct_out = bool(hp.get('require_direct_output', False))
        req_arena_handoff = bool(hp.get('require_arena_handoff', False))

        full_copies = 0
        hp_errors = []
        hop_details = []

        for idx, hop in enumerate(hops):
            if hop not in routes:
                hp_errors.append(f'Unknown route hop {hop!r}')
                continue
            src_mid, msg_name = hop.split('.', 1)
            if not modules[src_mid]['enabled']:
                hop_details.append({'hop': hop, 'skipped': 'module_disabled'})
                continue
            rlist = _route_targets(routes[hop])
            mp = modules[src_mid]

            # Count emitting transitions for this message & inspect concat prefix structure
            emit_rules = []
            for rule in mp['model'].get('transitions', []):
                for act in rule.get('actions', []):
                    k, p = next(iter(act.items()))
                    if k in ('emit', 'emit_if') and p['message'] == msg_name:
                        emit_rules.append((rule, act, p))

            # Analyze prefix lengths on payload concatenations
            prefix_info = []
            for rule, act, p in emit_rules:
                guard_ev_caps = _extract_guard_len_caps(rule['guard'])
                bcap = mp['byte_cap']
                bvar_caps = {
                    n: int(mp['byte_var_caps'].get(n, bcap))
                    for n, v in mp['model']['variables'].items()
                    if v['type'] == 'bytes'
                }
                ivbounds = _mp_int_var_bounds(mp)
                for fn, fv in p.get('fields', {}).items():
                    if isinstance(fv, dict) and fv.get('op') == 'bytes_concat':
                        leaves = _raw_concat_leaves(fv)
                        last_leaf = leaves[-1] if leaves else None
                        is_ev_tail = isinstance(last_leaf, dict) and set(last_leaf) == {'event'}
                        prefix_max = sum(
                            _expr_max_byte_len(lf, bvar_caps, guard_ev_caps, bcap, ivbounds)
                            for lf in leaves[:-1]
                        ) if leaves else 0
                        prefix_info.append({
                            'rule_id': rule['id'],
                            'field': fn,
                            'tail_is_event_payload': is_ev_tail,
                            'max_prefix_bytes': prefix_max,
                            'peak_arena': _rule_peak_arena(mp, rule, headroom),
                        })

            is_host_out = len(rlist) == 1 and rlist[0].get('kind') == 'host_out'
            direct_ok = (
                is_host_out
                and not rlist[0].get('when_field_eq')
                and not rlist[0].get('fields')
            )
            if req_direct_out and idx == len(hops) - 1 and not direct_ok:
                hp_errors.append(f'Final hop {hop!r} does not qualify for direct host_out fast path')

            # Copy counting: first payload-tail allocation costs 1 copy if emitted; in-place headroom costs 0!
            # Subsequent hop reusing arena costs 0 if `peak_arena <= shared_arena_cap // 2` & headroom fits
            if idx == 0:
                if prefix_info and any(pi['tail_is_event_payload'] for pi in prefix_info):
                    full_copies += 1
                elif rlist and rlist[0].get('kind') != 'host_out':
                    # Initial hop forwards payload slice or constructs frame once
                    full_copies += 1
            else:
                # Downstream module framing an incoming payload
                for pi in prefix_info:
                    if not pi['tail_is_event_payload']:
                        continue
                    fits_hr = pi['max_prefix_bytes'] <= headroom
                    if req_prepend and not fits_hr:
                        hp_errors.append(
                            f'{hop} ({pi["rule_id"]}): prefix {pi["max_prefix_bytes"]} B > headroom {headroom} B'
                        )
                    if not fits_hr:
                        full_copies += 1

            # Check arena handoff limit for non-host-out hops
            if req_arena_handoff and not direct_ok:
                for pi in prefix_info:
                    if pi['peak_arena'] > bus_cfg['shared_arena_cap'] // 2:
                        hp_errors.append(
                            f'{hop} ({pi["rule_id"]}): rule peak arena {pi["peak_arena"]} B exceeds '
                            f'shared_arena_cap/2 ({bus_cfg["shared_arena_cap"] // 2} B)'
                        )

            hop_details.append({
                'hop': hop,
                'direct_host_out': direct_ok,
                'emit_rules': len(emit_rules),
                'concat_sites': prefix_info[:6],
            })

        if full_copies > max_copies:
            hp_errors.append(
                f'{hp_id}: full-packet copies {full_copies} exceeds max_full_packet_copies={max_copies}'
            )
        errors.extend(f'{hp_id}: {e}' for e in hp_errors)
        path_reports.append({
            'id': hp_id,
            'status': 'pass' if not hp_errors else 'fail',
            'full_packet_copies': full_copies,
            'max_full_packet_copies': max_copies,
            'hops': hop_details,
            'errors': hp_errors,
        })

    return {
        'status': 'pass' if not errors else 'fail',
        'hot_paths': path_reports,
        'errors': errors,
    }


def _check_complexity_and_stack(recipe: dict, modules: dict, nfr: dict) -> dict:
    """Verify DAG acyclicity, depth bound, and C stack budget."""
    contracts = nfr.get('static_contracts', {})
    max_dag_budget = int(contracts.get('max_bus_dag_depth', 32))
    max_sync_depth_budget = int(contracts.get('max_sync_call_depth', 6))
    max_stack_budget = int(contracts.get('max_sync_stack_bytes', 4096))
    tbl_bounds = contracts.get('table_lookup_bounds', {})

    routes = recipe.get('routes', {})

    # Match verify_system_composition.py DAG: (ev|tm) -> msg -> target_ev
    nodes: set[str] = set()
    edges: dict[str, set[str]] = defaultdict(set)
    for mid, mp in modules.items():
        if not mp['enabled']:
            continue
        for rule in mp['model'].get('transitions', []):
            evnode = f'ev:{mid}.{rule["event"]}'
            nodes.add(evnode)
            for act in rule.get('actions', []):
                k, p = next(iter(act.items()))
                if k in ('emit', 'emit_if'):
                    mnode = f'msg:{mid}.{p["message"]}'
                    nodes.add(mnode)
                    edges[evnode].add(mnode)
                    for r in _route_targets(routes.get(f'{mid}.{p["message"]}', [])):
                        tmid = r.get('target')
                        tev = r.get('event')
                        if tmid and tev and tmid in modules and modules[tmid]['enabled']:
                            tnode = f'ev:{tmid}.{tev}'
                            nodes.add(tnode)
                            edges[mnode].add(tnode)

    state_vis: dict[str, int] = {}
    depth_memo: dict[str, int] = {}
    cycles: list[str] = []

    def dfs(u: str) -> int:
        st = state_vis.get(u, 0)
        if st == 1:
            cycles.append(u)
            return 0
        if st == 2:
            return depth_memo[u]
        state_vis[u] = 1
        best = 0
        for v in edges.get(u, ()):
            best = max(best, 1 + dfs(v))
        state_vis[u] = 2
        depth_memo[u] = best
        return best

    max_dag = 0
    for n in sorted(nodes):
        max_dag = max(max_dag, dfs(n))

    # Iterative bus dispatch keeps C recursion depth to 1; host_out direct callback adds +1 -> 2
    sync_depth = 2
    # Max per-step C stack frame: locals + fsa_val_t emit args + pk32/slice scratch (~512B typical)
    max_fields = 1
    for mp in modules.values():
        for ms in mp['model'].get('messages', {}).values():
            max_fields = max(max_fields, len(ms.get('fields', {})))
    est_stack = 256 + max_fields * 24 + 128

    errors = []
    if cycles:
        errors.append(f'Cross-module route cycle detected at: {cycles[:5]}')
    if max_dag > max_dag_budget:
        errors.append(f'Bus DAG depth {max_dag} exceeds max_bus_dag_depth={max_dag_budget}')
    if sync_depth > max_sync_depth_budget:
        errors.append(f'Sync call depth {sync_depth} exceeds max_sync_call_depth={max_sync_depth_budget}')
    if est_stack > max_stack_budget:
        errors.append(f'Estimated sync C stack {est_stack} B exceeds max_sync_stack_bytes={max_stack_budget}')
    for mid, max_cap in tbl_bounds.items():
        if mid in modules and modules[mid]['enabled'] and modules[mid]['capacity'] > int(max_cap):
            errors.append(
                f'{mid} capacity {modules[mid]["capacity"]} exceeds table_lookup_bounds={max_cap}'
            )

    return {
        'status': 'pass' if not errors else 'fail',
        'max_bus_dag_depth': max_dag,
        'max_bus_dag_budget': max_dag_budget,
        'sync_call_depth': sync_depth,
        'estimated_sync_stack_bytes': est_stack,
        'max_sync_stack_bytes': max_stack_budget,
        'errors': errors,
    }


def check_nfr(nfr_path: Path) -> dict:
    """Run Stage 1 + Stage 2 NFR verification for `nfr_path`."""
    nfr, recipe_path, repo_root, recipe = load_nfr_spec(nfr_path)
    modules, _, bus_cfg = load_effective_modules(recipe, recipe_path.parent, nfr)

    stage1 = check_stage1_params(nfr, modules, recipe, repo_root, bus_cfg)
    bvc = _check_byte_var_caps(modules, nfr)
    ram = _check_symbolic_ram(recipe, modules, bus_cfg, nfr)
    arena = _check_arena_cap(modules, bus_cfg, nfr)
    hp = _check_hot_paths(recipe, modules, bus_cfg, nfr)
    comp = _check_complexity_and_stack(recipe, modules, nfr)

    all_errors = (
        stage1['errors']
        + bvc['errors']
        + ram['errors']
        + arena['errors']
        + hp['errors']
        + comp['errors']
    )
    return {
        'schema': 'fsa-nfr-report-v1',
        'status': 'pass' if not all_errors else 'fail',
        'profile': nfr['profile'],
        'target': nfr['target'],
        'nfr_file': str(nfr_path),
        'stage1_param_bounds': stage1,
        'stage2_static_contracts': {
            'byte_var_caps': bvc,
            'symbolic_ram': ram,
            'arena_cap': arena,
            'hot_paths': hp,
            'complexity_and_stack': comp,
        },
        'errors': all_errors,
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('nfr', type=Path)
    parser.add_argument('--out', type=Path, default=None)
    args = parser.parse_args(argv)
    try:
        res = check_nfr(args.nfr)
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(json.dumps(res, indent=2) + '\n', encoding='utf-8')
        print(json.dumps(res))
        return 0 if res['status'] == 'pass' else 2
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        print(json.dumps({'status': 'rejected', 'reason': str(exc)}), file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
