"""Independent Clang AST frontend for `fsa-system-v1` C99 system files (M4).

Zero protocol-specific names or routing answers are hardcoded here.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
from typing import Any


class TVSystemFrontendError(ValueError):
    """Fail-closed error when a system C file violates the supported AST subset."""


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _unwrap(node: dict[str, Any] | None) -> dict[str, Any] | None:
    while node and node.get('kind') in (
        'ImplicitCastExpr', 'ParenExpr', 'CStyleCastExpr', 'ExprWithCleanups',
        'MaterializeTemporaryExpr', 'FullExpr', 'ConstantExpr',
    ):
        inner = node.get('inner') or []
        if not inner:
            break
        node = inner[0]
    return node


def _eval_const_int(node: dict[str, Any] | None, enums: dict[str, int]) -> int:
    n = _unwrap(node)
    if not n:
        raise TVSystemFrontendError('Empty constant integer AST node')
    k = n.get('kind')
    if k == 'IntegerLiteral':
        return int(n['value'])
    if k == 'CharacterLiteral':
        return int(n['value'])
    if k == 'DeclRefExpr':
        name = n.get('referencedDecl', {}).get('name', '')
        if name in enums:
            return enums[name]
        raise TVSystemFrontendError(f'Unknown constant identifier {name!r}')
    if k == 'UnaryOperator':
        op = n.get('opcode')
        v = _eval_const_int(n['inner'][0], enums)
        if op == '-':
            return -v
        if op == '+':
            return v
        raise TVSystemFrontendError(f'Unsupported unary op in const int: {op}')
    if k == 'BinaryOperator':
        op = n.get('opcode')
        lv = _eval_const_int(n['inner'][0], enums)
        rv = _eval_const_int(n['inner'][1], enums)
        if op == '+':
            return lv + rv
        if op == '-':
            return lv - rv
        if op == '*':
            return lv * rv
        raise TVSystemFrontendError(f'Unsupported binary op in const int: {op}')
    raise TVSystemFrontendError(f'Unsupported const int node kind: {k}')


def _walk_all(node: Any):
    if isinstance(node, dict):
        yield node
        for ch in node.get('inner') or ():
            yield from _walk_all(ch)


def _node_name(node: dict[str, Any] | None) -> str:
    n = _unwrap(node)
    if not n:
        return ''
    if n.get('kind') == 'DeclRefExpr':
        return n.get('referencedDecl', {}).get('name', '')
    if n.get('kind') == 'MemberExpr':
        return n.get('name', '')
    return ''


def _is_member(node: dict[str, Any] | None, member_name: str, base_name: str | None = None) -> bool:
    n = _unwrap(node)
    if not n or n.get('kind') != 'MemberExpr':
        return False
    if n.get('name') != member_name:
        return False
    if base_name is None:
        return True
    base = _unwrap((n.get('inner') or [None])[0])
    return _node_name(base) == base_name


def _extract_field_idx(node: dict[str, Any] | None) -> int | None:
    """Match `it->fields[idx]`, `it->fields[idx].i64`, `it->fields[idx].bytes`, `it->fields[idx].bytes.len`."""
    n = _unwrap(node)
    if not n:
        return None
    while n and n.get('kind') == 'MemberExpr' and n.get('name') in ('i64', 'bytes', 'len'):
        n = _unwrap((n.get('inner') or [None])[0])
    if not n or n.get('kind') != 'ArraySubscriptExpr':
        return None
    inner = n.get('inner') or []
    if len(inner) != 2:
        return None
    if not _is_member(inner[0], 'fields'):
        return None
    idx_n = _unwrap(inner[1])
    if idx_n and idx_n.get('kind') == 'IntegerLiteral':
        return int(idx_n['value'])
    return None


def _is_field_bytes_len(node: dict[str, Any] | None) -> int | None:
    n = _unwrap(node)
    if n and n.get('kind') == 'MemberExpr' and n.get('name') == 'len':
        sub = _unwrap((n.get('inner') or [None])[0])
        if sub and sub.get('kind') == 'MemberExpr' and sub.get('name') == 'bytes':
            return _extract_field_idx(sub)
    return None


def _extract_guard_conjuncts(node: dict[str, Any] | None, enums: dict[str, int]) -> list[dict[str, Any]]:
    n = _unwrap(node)
    if not n:
        return []
    if n.get('kind') == 'BinaryOperator' and n.get('opcode') == '&&':
        return (
            _extract_guard_conjuncts(n['inner'][0], enums)
            + _extract_guard_conjuncts(n['inner'][1], enums)
        )
    if n.get('kind') == 'BinaryOperator' and n.get('opcode') == '==':
        lhs, rhs = _unwrap(n['inner'][0]), _unwrap(n['inner'][1])
        blen_idx = _is_field_bytes_len(lhs)
        if blen_idx is not None:
            return [{'kind': 'bytes_len_eq', 'field': blen_idx, 'value': _eval_const_int(rhs, enums)}]
        fidx = _extract_field_idx(lhs)
        if fidx is not None:
            return [{'kind': 'field_eq_int', 'field': fidx, 'value': _eval_const_int(rhs, enums)}]
        raise TVSystemFrontendError(f'Unsupported route guard equality: {lhs.get("kind")} == {rhs.get("kind")}')
    raise TVSystemFrontendError(f'Unsupported route guard expression: {n.get("kind")} {n.get("opcode", "")}')


def _extract_state_filter(cond: dict[str, Any] | None, enums: dict[str, int]) -> dict[str, Any]:
    """Parse `!(cand->state == S1 || cand->state == S2)` or `cand->state == S1 || cand->state == S2`."""
    n = _unwrap(cond)
    if not n:
        raise TVSystemFrontendError('Empty state filter')
    negated = False
    if n.get('kind') == 'UnaryOperator' and n.get('opcode') == '!':
        negated = True
        n = _unwrap(n['inner'][0])

    def _collect_eqs(x: dict[str, Any] | None, op: str) -> list[int]:
        x = _unwrap(x)
        if x and x.get('kind') == 'BinaryOperator' and x.get('opcode') == op:
            return _collect_eqs(x['inner'][0], op) + _collect_eqs(x['inner'][1], op)
        if x and x.get('kind') == 'BinaryOperator' and x.get('opcode') == '==':
            if _is_member(x['inner'][0], 'state', 'cand'):
                return [_eval_const_int(x['inner'][1], enums)]
        raise TVSystemFrontendError(f'Unsupported state filter expr: {x.get("kind") if x else None}')

    states = _collect_eqs(n, '||')
    return {'mode': 'in' if negated else 'not_in', 'states': states}


def _extract_cand_match(stmt: dict[str, Any], enums: dict[str, int]) -> dict[str, Any] | None:
    """Parse a single `if (...) continue;` filter inside a slot-scan `for` loop."""
    if stmt.get('kind') != 'IfStmt':
        return None
    inner = stmt.get('inner') or []
    if len(inner) < 2:
        return None
    cond = _unwrap(inner[0])
    # Scalar: `cand->v[k] != it->fields[f].i64` or `cand->v[k] != INT64_C(c)`
    if cond and cond.get('kind') == 'BinaryOperator' and cond.get('opcode') == '!=':
        lhs, rhs = _unwrap(cond['inner'][0]), _unwrap(cond['inner'][1])
        if lhs and lhs.get('kind') == 'ArraySubscriptExpr' and _is_member(lhs['inner'][0], 'v', 'cand'):
            vslot = _eval_const_int(lhs['inner'][1], enums)
            fidx = _extract_field_idx(rhs)
            if fidx is not None:
                return {'kind': 'svar_eq_field', 'slot': vslot, 'field': fidx}
            return {'kind': 'svar_eq_int', 'slot': vslot, 'value': _eval_const_int(rhs, enums)}
    # Bytes: `!bytes_match(prefix_bvar_cptr(cand, k), cand->blen[k], it->fields[f].bytes, wild)`
    if cond and cond.get('kind') == 'UnaryOperator' and cond.get('opcode') == '!':
        call = _unwrap(cond['inner'][0])
        if call and call.get('kind') == 'CallExpr':
            cname = _node_name(call['inner'][0])
            if cname.endswith('_bytes_match') and len(call['inner']) == 5:
                bvar_call = _unwrap(call['inner'][1])
                if not bvar_call or bvar_call.get('kind') != 'CallExpr' or len(bvar_call['inner']) != 3:
                    raise TVSystemFrontendError('Malformed bytes_match bvar argument')
                bslot = _eval_const_int(bvar_call['inner'][2], enums)
                fidx = _extract_field_idx(call['inner'][3])
                wild = _eval_const_int(call['inner'][4], enums)
                if fidx is None:
                    raise TVSystemFrontendError('Malformed bytes_match field argument')
                return {'kind': 'bvar_eq_field', 'slot': bslot, 'field': fidx, 'wild': wild}
    # State filter
    sf = _extract_state_filter(cond, enums)
    return {'kind': 'state_filter', **sf}


def _extract_rargs_decl(stmt: dict[str, Any], enums: dict[str, int]) -> tuple[str, list[dict[str, Any]]] | None:
    if stmt.get('kind') != 'DeclStmt':
        return None
    for d in stmt.get('inner') or ():
        if d.get('kind') == 'VarDecl' and d.get('name') == 'rargs':
            init = _unwrap((d.get('inner') or [None])[0])
            if not init or init.get('kind') != 'InitListExpr':
                raise TVSystemFrontendError('Malformed rargs initializer')
            args: list[dict[str, Any]] = []
            for el in init.get('inner') or ():
                el_u = _unwrap(el)
                fidx = _extract_field_idx(el_u)
                if fidx is not None:
                    args.append({'kind': 'field', 'field': fidx})
                elif el_u and el_u.get('kind') == 'CallExpr':
                    cname = _node_name(el_u['inner'][0])
                    if cname == 'fsa_val_int':
                        args.append({'kind': 'int', 'value': _eval_const_int(el_u['inner'][1], enums)})
                    elif cname == 'fsa_val_bool':
                        args.append({'kind': 'bool', 'value': bool(_eval_const_int(el_u['inner'][1], enums))})
                    elif cname == 'fsa_val_seq32':
                        args.append({'kind': 'seq32', 'value': _eval_const_int(el_u['inner'][1], enums)})
                    elif cname == 'fsa_val_str_id':
                        args.append({'kind': 'string_id', 'value': _eval_const_int(el_u['inner'][1], enums)})
                    elif cname == 'fsa_val_bytes':
                        ln = _eval_const_int(el_u['inner'][2], enums)
                        vals: list[int] = []
                        if ln > 0:
                            lit_arr = _unwrap(el_u['inner'][1])
                            if lit_arr and lit_arr.get('kind') == 'CompoundLiteralExpr':
                                il = _unwrap(lit_arr['inner'][0])
                                vals = [_eval_const_int(x, enums) for x in (il.get('inner') or [])]
                        args.append({'kind': 'bytes', 'value': vals})
                    else:
                        raise TVSystemFrontendError(f'Unsupported rargs helper call: {cname!r}')
                else:
                    raise TVSystemFrontendError(f'Unsupported rargs element: {el_u.get("kind") if el_u else None}')
            return ('rargs', args)
    return None


def _extract_step_mod_call(node: dict[str, Any], enums: dict[str, int], sys_pfx: str,
                           local_rargs: dict[str, list[dict[str, Any]]]) -> dict[str, Any] | None:
    u = _unwrap(node)
    if not u or u.get('kind') != 'CallExpr':
        return None
    cname = _node_name(u['inner'][0])
    if cname != f'{sys_pfx}_step_mod':
        return None
    cargs = u['inner'][1:]
    if len(cargs) != 7:
        raise TVSystemFrontendError(f'Unexpected {cname} arity: {len(cargs)}')
    mod_id = _eval_const_int(cargs[1], enums)
    ev_id = _eval_const_int(cargs[4], enums)
    nargs = _eval_const_int(cargs[6], enums)
    arg_src = _unwrap(cargs[5])
    if nargs == 0:
        arg_specs: list[dict[str, Any]] = []
    elif _is_member(arg_src, 'fields'):
        arg_specs = [{'kind': 'field', 'field': i} for i in range(nargs)]
    elif arg_src and arg_src.get('kind') == 'DeclRefExpr' and _node_name(arg_src) in local_rargs:
        arg_specs = list(local_rargs[_node_name(arg_src)])
        if len(arg_specs) != nargs:
            raise TVSystemFrontendError(f'rargs length {len(arg_specs)} != nargs {nargs}')
    else:
        raise TVSystemFrontendError(f'Unsupported {cname} args expression: {arg_src.get("kind") if arg_src else None}')
    return {
        'target_mod': mod_id,
        'target_ev': ev_id,
        'nargs': nargs,
        'args': arg_specs,
    }


def _extract_on_output_call(node: dict[str, Any], enums: dict[str, int]) -> int | None:
    u = _unwrap(node)
    if not u or u.get('kind') != 'CallExpr':
        return None
    callee = _unwrap(u['inner'][0])
    if callee and callee.get('kind') == 'MemberExpr' and callee.get('name') == 'on_output':
        if len(u['inner']) >= 3:
            return _eval_const_int(u['inner'][2], enums)
    return None


def _parse_branch_block(block: dict[str, Any], enums: dict[str, int], sys_pfx: str) -> dict[str, Any]:
    """Parse a single route branch compound statement (direct step, host_out, lookup, upsert, fork)."""
    stmts = list(block.get('inner') or [])
    # Unwrap outer `if (!matched) { ... }` if present
    while len(stmts) == 1 and stmts[0].get('kind') == 'CompoundStmt':
        stmts = list(stmts[0].get('inner') or [])

    guards: list[dict[str, Any]] = []
    local_rargs: dict[str, list[dict[str, Any]]] = {}
    match_conds: list[dict[str, Any]] = []
    slot_mode: str = 'singleton'
    fork_fn: str | None = None
    upsert_fn: str | None = None
    step_info: dict[str, Any] | None = None
    out_id: int | None = None
    has_label_skip = False

    def _visit(s: dict[str, Any]) -> None:
        nonlocal slot_mode, fork_fn, upsert_fn, step_info, out_id, has_label_skip
        k = s.get('kind')
        if k == 'LabelStmt':
            has_label_skip = True
            return
        if k == 'CompoundStmt':
            for sub in s.get('inner') or ():
                _visit(sub)
            return
        if k == 'DeclStmt':
            ra = _extract_rargs_decl(s, enums)
            if ra is not None:
                local_rargs[ra[0]] = ra[1]
            return
        if k == 'NullStmt':
            return
        if k == 'IfStmt':
            inner = s.get('inner') or []
            cond = _unwrap(inner[0]) if inner else None
            then_s = inner[1] if len(inner) > 1 else None
            # Guard jump: `if (!(g)) goto lbl;`
            if then_s and then_s.get('kind') == 'GotoStmt' and cond and cond.get('kind') == 'UnaryOperator' and cond.get('opcode') == '!':
                guards.extend(_extract_guard_conjuncts(cond['inner'][0], enums))
                return
            # Direct `if (sys->on_output) sys->on_output(...)`
            if cond and _is_member(cond, 'on_output', 'sys'):
                oid = _extract_on_output_call(then_s, enums)
                if oid is not None:
                    out_id = oid
                return
            # Upsert fallback: `if (target_slot < 0) target_slot = sys_upsert_slot_*(sys);`
            if then_s and then_s.get('kind') == 'BinaryOperator' and then_s.get('opcode') == '=':
                rhs = _unwrap(then_s['inner'][1])
                if rhs and rhs.get('kind') == 'CallExpr':
                    cn = _node_name(rhs['inner'][0])
                    if '_upsert_slot_' in cn:
                        slot_mode = 'upsert'
                        upsert_fn = cn
                        return
            # Fork: `if (target_slot >= 0) { target_slot = sys_fork_*(sys, target_slot); ... }`
            if then_s and then_s.get('kind') == 'CompoundStmt':
                for sub in then_s.get('inner') or ():
                    if sub.get('kind') == 'BinaryOperator' and sub.get('opcode') == '=':
                        rhs = _unwrap(sub['inner'][1])
                        if rhs and rhs.get('kind') == 'CallExpr' and '_fork_' in _node_name(rhs['inner'][0]):
                            slot_mode = 'fork_lookup'
                            fork_fn = _node_name(rhs['inner'][0])
                    _visit(sub)
                return
            if then_s and then_s.get('kind') == 'BinaryOperator' and then_s.get('opcode') == '=':
                return
            # Step call inside `if (target_slot >= 0)`
            if then_s:
                _visit(then_s)
            return
        if k == 'ForStmt':
            if slot_mode == 'singleton':
                slot_mode = 'lookup'
            body = (s.get('inner') or [None])[-1]
            if body and body.get('kind') == 'CompoundStmt':
                for bsub in body.get('inner') or ():
                    mc = _extract_cand_match(bsub, enums)
                    if mc is not None:
                        match_conds.append(mc)
            return
        if k == 'BinaryOperator' and s.get('opcode') == '=':
            return
        si = _extract_step_mod_call(s, enums, sys_pfx, local_rargs)
        if si is not None:
            if step_info is not None:
                raise TVSystemFrontendError('Multiple step_mod calls in a single branch block')
            step_info = si
            return

    for st in stmts:
        _visit(st)

    if out_id is not None and step_info is None:
        return {'kind': 'host_out', 'guards': guards, 'out_id': out_id}
    if step_info is None:
        raise TVSystemFrontendError('Could not extract step_mod or on_output from branch block')
    return {
        'kind': slot_mode,
        'guards': guards,
        'match_conds': match_conds,
        'fork_fn': fork_fn,
        'upsert_fn': upsert_fn,
        **step_info,
    }


def _parse_complex_case(case_stmt: dict[str, Any], enums: dict[str, int], sys_pfx: str) -> list[dict[str, Any]]:
    """Parse one `case N: { ... break; }` block inside `switch (re.dst)`."""
    branches: list[dict[str, Any]] = []

    def _collect_stmts(s: dict[str, Any]) -> None:
        k = s.get('kind')
        if k == 'CaseStmt':
            inner = s.get('inner') or []
            if len(inner) >= 2:
                _collect_stmts(inner[-1])
            return
        if k == 'CompoundStmt':
            subs = list(s.get('inner') or [])
            # Check if this compound statement is a lookup-chain container (`int matched = 0; ...`)
            has_matched = any(
                x.get('kind') == 'DeclStmt' and any(d.get('name') == 'matched' for d in (x.get('inner') or []))
                for x in subs
            )
            if has_matched:
                for x in subs:
                    if x.get('kind') == 'DeclStmt':
                        continue
                    if x.get('kind') == 'IfStmt':
                        cond = _unwrap(x['inner'][0])
                        if cond and cond.get('kind') == 'UnaryOperator' and cond.get('opcode') == '!' and _node_name(cond['inner'][0]) == 'matched':
                            branches.append(_parse_branch_block(x['inner'][1], enums, sys_pfx))
                            continue
                    if x.get('kind') == 'CompoundStmt':
                        branches.append(_parse_branch_block(x, enums, sys_pfx))
                return
            # Otherwise each child compound stmt is an independent fanout action (or a single branch)
            if any(x.get('kind') == 'CompoundStmt' for x in subs):
                for x in subs:
                    if x.get('kind') == 'CompoundStmt':
                        # Check if nested matched container
                        inner_subs = list(x.get('inner') or [])
                        if any(y.get('kind') == 'DeclStmt' and any(d.get('name') == 'matched' for d in (y.get('inner') or [])) for y in inner_subs):
                            _collect_stmts(x)
                        else:
                            branches.append(_parse_branch_block(x, enums, sys_pfx))
                    elif x.get('kind') not in ('BreakStmt', 'NullStmt'):
                        _collect_stmts(x)
                return
            # Single inline branch inside case
            if any(x.get('kind') not in ('BreakStmt', 'NullStmt') for x in subs):
                branches.append(_parse_branch_block(s, enums, sys_pfx))
            return
        if k in ('BreakStmt', 'NullStmt'):
            return

    _collect_stmts(case_stmt)
    return branches


def _dump_macros(c_path: Path, include_dirs: list[Path], defines: list[str], clang: str) -> dict[str, str]:
    cmd = [clang, '-dM', '-E', '-std=c99']
    for d in include_dirs:
        cmd.extend(['-I', str(d)])
    for df in defines:
        cmd.extend(['-D', df])
    cmd.append(str(c_path))
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=60)
    if proc.returncode != 0:
        raise TVSystemFrontendError(f'clang macro dump failed:\n{proc.stderr}')
    out: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        m = re.match(r'^#define\s+([A-Za-z_][A-Za-z0-9_]*)\s*(.*)$', line)
        if m:
            out[m.group(1)] = m.group(2).strip()
    return out


def _dump_ast_json(c_path: Path, include_dirs: list[Path], defines: list[str], clang: str) -> dict[str, Any]:
    cmd = [clang, '-Xclang', '-ast-dump=json', '-fsyntax-only', '-std=c99', '-Wno-unused-function', '-Wno-unused-parameter']
    for d in include_dirs:
        cmd.extend(['-I', str(d)])
    for df in defines:
        cmd.extend(['-D', df])
    cmd.append(str(c_path))
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=120)
    if proc.returncode != 0:
        raise TVSystemFrontendError(f'clang AST dump failed:\n{proc.stderr}')
    return json.loads(proc.stdout)


def _dump_headers(c_path: Path, include_dirs: list[Path], defines: list[str], clang: str) -> list[str]:
    cmd = [clang, '-M', '-std=c99']
    for d in include_dirs:
        cmd.extend(['-I', str(d)])
    for df in defines:
        cmd.extend(['-D', df])
    cmd.append(str(c_path))
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=60)
    if proc.returncode != 0:
        return []
    txt = proc.stdout.replace('\\\n', ' ')
    if ':' in txt:
        txt = txt.split(':', 1)[1]
    return [tok for tok in txt.split() if tok.endswith('.h')]


def parse_system_c(
    c_path: Path,
    *,
    include_dirs: list[Path],
    defines: list[str] | None = None,
    clang: str = 'clang',
) -> dict[str, Any]:
    """Independently parse a generated `fsa-system-v1` C99 file via Clang JSON AST."""
    c_path = Path(c_path).resolve()
    if not c_path.is_file():
        raise TVSystemFrontendError(f'Missing system C file: {c_path}')
    defs = list(defines or [])
    macros = _dump_macros(c_path, include_dirs, defs, clang)
    ast = _dump_ast_json(c_path, include_dirs, defs, clang)
    headers = _dump_headers(c_path, include_dirs, defs, clang)

    # Collect enum constants
    enums: dict[str, int] = {}
    for node in _walk_all(ast):
        if node.get('kind') == 'EnumConstantDecl' and 'name' in node:
            val = node.get('value')
            if val is None and node.get('inner'):
                try:
                    val = _eval_const_int(node['inner'][0], enums)
                except TVSystemFrontendError:
                    continue
            if val is not None:
                enums[node['name']] = int(val)

    # Discover system prefix from `<sys>_drain_bus`
    funcs: dict[str, dict[str, Any]] = {}
    vars_decl: dict[str, dict[str, Any]] = {}
    for node in ast.get('inner') or ():
        if node.get('kind') == 'FunctionDecl' and node.get('inner') and any(c.get('kind') == 'CompoundStmt' for c in node['inner']):
            funcs[node['name']] = node
        elif node.get('kind') == 'VarDecl' and 'name' in node:
            vars_decl[node['name']] = node

    drain_names = [n for n in funcs if n.endswith('_drain_bus')]
    if len(drain_names) != 1:
        raise TVSystemFrontendError(f'Expected exactly one *_drain_bus function, found {drain_names}')
    sys_pfx = drain_names[0][:-len('_drain_bus')]
    SYS_PFX = sys_pfx.upper()

    def _mac_int(suffix: str, default: int | None = None) -> int:
        k = f'{SYS_PFX}_{suffix}'
        if k not in macros:
            if default is not None:
                return default
            raise TVSystemFrontendError(f'Missing macro {k}')
        raw = macros[k].rstrip('uUlL')
        return int(raw, 0)

    num_modules = enums.get(f'{SYS_PFX}_NUM_MODULES')
    if num_modules is None:
        raise TVSystemFrontendError(f'Missing enum {SYS_PFX}_NUM_MODULES')
    num_host_outputs = enums.get(f'{SYS_PFX}_NUM_HOST_OUTPUTS', 0)
    bus_queue_cap = _mac_int('BUS_QUEUE_CAP')
    bus_pool_bytes = _mac_int('BUS_POOL_BYTES')
    bus_max_fields = _mac_int('BUS_MAX_FIELDS')
    shared_arena_cap = _mac_int('SHARED_ARENA_CAP')

    # Parse `mod_msg_route` 2D table
    mmr_decl = vars_decl.get(f'{sys_pfx}_mod_msg_route')
    if not mmr_decl or not mmr_decl.get('inner'):
        raise TVSystemFrontendError(f'Missing {sys_pfx}_mod_msg_route table')
    mmr_init = _unwrap(mmr_decl['inner'][0])
    mod_msg_route: list[list[int]] = []
    for row in mmr_init.get('inner') or ():
        row_u = _unwrap(row)
        mod_msg_route.append([_eval_const_int(el, enums) for el in (row_u.get('inner') or [])])

    # Parse `route_tbl`
    rt_decl = vars_decl.get(f'{sys_pfx}_route_tbl')
    if not rt_decl or not rt_decl.get('inner'):
        raise TVSystemFrontendError(f'Missing {sys_pfx}_route_tbl table')
    rt_init = _unwrap(rt_decl['inner'][0])
    route_tbl: list[dict[str, int]] = []
    for entry in rt_init.get('inner') or ():
        e_u = _unwrap(entry)
        vals = [_eval_const_int(el, enums) for el in (e_u.get('inner') or [])]
        if len(vals) != 4:
            raise TVSystemFrontendError(f'Unexpected route_tbl entry arity: {len(vals)}')
        route_tbl.append({'kind': vals[0], 'dst': vals[1], 'ev': vals[2], 'nargs': vals[3]})

    # Parse `try_direct_output`
    tdo_fn = funcs.get(f'{sys_pfx}_try_direct_output')
    if not tdo_fn:
        raise TVSystemFrontendError(f'Missing {sys_pfx}_try_direct_output')
    tdo_checks_kind0 = False
    tdo_calls_on_output = False
    for n in _walk_all(tdo_fn):
        if n.get('kind') == 'BinaryOperator' and n.get('opcode') == '==':
            if _is_member(n['inner'][0], 'kind', 're'):
                try:
                    if _eval_const_int(n['inner'][1], enums) == 0:
                        tdo_checks_kind0 = True
                except TVSystemFrontendError:
                    pass
        if n.get('kind') == 'CallExpr' and _is_member(n['inner'][0], 'on_output', 'sys'):
            tdo_calls_on_output = True

    # Parse `on_mod_emit`
    ome_fn = funcs.get(f'{sys_pfx}_on_mod_emit')
    if not ome_fn:
        raise TVSystemFrontendError(f'Missing {sys_pfx}_on_mod_emit')
    ome_body = next(c for c in ome_fn['inner'] if c.get('kind') == 'CompoundStmt')
    direct_out_guarded = False
    overflow_guarded = False
    enqueue_wrap_mod = False
    enqueue_count_inc = False
    pool_alloc_checked = False
    tail_assigns: list[bool] = []
    for stmt in _walk_all(ome_body):
        if stmt.get('kind') == 'IfStmt':
            cond = _unwrap(stmt['inner'][0])
            # Check `sys->bus_count == 0U && sys_try_direct_output(...)`
            if (
                cond and cond.get('kind') == 'BinaryOperator' and cond.get('opcode') == '&&'
                and any(n.get('kind') == 'BinaryOperator' and n.get('opcode') == '==' and _is_member(n['inner'][0], 'bus_count', 'sys') for n in _walk_all(cond['inner'][0]))
                and any(n.get('kind') == 'CallExpr' and _node_name(n['inner'][0]) == f'{sys_pfx}_try_direct_output' for n in _walk_all(cond['inner'][1]))
            ):
                direct_out_guarded = True
            if (
                cond and cond.get('kind') == 'BinaryOperator' and cond.get('opcode') == '>='
                and _is_member(cond['inner'][0], 'bus_count', 'sys')
            ):
                overflow_guarded = True
        if stmt.get('kind') == 'BinaryOperator' and stmt.get('opcode') == '=':
            if _is_member(stmt['inner'][0], 'bus_tail', 'sys'):
                tail_assigns.append(any(n.get('kind') == 'BinaryOperator' and n.get('opcode') == '%' for n in _walk_all(stmt['inner'][1])))
        if stmt.get('kind') == 'UnaryOperator' and stmt.get('opcode') == '++':
            if _is_member(stmt['inner'][0], 'bus_count', 'sys'):
                enqueue_count_inc = True
    enqueue_wrap_mod = bool(tail_assigns) and all(tail_assigns)
    has_pool_need_check = any(
        n.get('kind') == 'BinaryOperator' and n.get('opcode') == '>' and _node_name(n['inner'][0]) == 'need'
        for n in _walk_all(ome_body)
    )
    has_pool_used_check = any(
        n.get('kind') == 'BinaryOperator' and n.get('opcode') in ('==', '>') and _is_member(n['inner'][0], 'bus_pool_used', 'sys')
        for n in _walk_all(ome_body)
    )
    has_pool_head_tail_check = any(
        n.get('kind') == 'BinaryOperator' and n.get('opcode') in ('>', '>=')
        and (_is_member(n['inner'][0], 'bus_pool_tail', 'sys') or _is_member(n['inner'][0], 'bus_pool_head', 'sys'))
        for n in _walk_all(ome_body)
    )
    pool_alloc_checked = has_pool_need_check and has_pool_used_check and has_pool_head_tail_check

    # Parse `drain_bus`
    drain_fn = funcs[drain_names[0]]
    drain_loop_ok = False
    dequeue_wrap_mod = False
    dequeue_count_dec = False
    pool_release_ok = False
    pool_reset_empty_ok = False
    complex_cases: dict[int, list[dict[str, Any]]] = {}

    for n in _walk_all(drain_fn):
        if n.get('kind') == 'WhileStmt':
            wcond = _unwrap(n['inner'][0])
            if wcond and wcond.get('kind') == 'BinaryOperator' and wcond.get('opcode') == '>' and _is_member(wcond['inner'][0], 'bus_count', 'sys'):
                drain_loop_ok = True
        if n.get('kind') == 'BinaryOperator' and n.get('opcode') == '=':
            if _is_member(n['inner'][0], 'bus_head', 'sys'):
                if any(x.get('kind') == 'BinaryOperator' and x.get('opcode') == '%' for x in _walk_all(n['inner'][1])):
                    dequeue_wrap_mod = True
            if _is_member(n['inner'][0], 'bus_pool_used', 'sys'):
                pool_reset_empty_ok = True
        if n.get('kind') == 'CompoundAssignOperator' and n.get('opcode') == '-=':
            if _is_member(n['inner'][0], 'bus_pool_used', 'sys'):
                pool_release_ok = True
        if n.get('kind') == 'UnaryOperator' and n.get('opcode') == '--':
            if _is_member(n['inner'][0], 'bus_count', 'sys'):
                dequeue_count_dec = True
        if n.get('kind') == 'SwitchStmt':
            sw_cond = _unwrap(n['inner'][0])
            if _is_member(sw_cond, 'dst', 're'):
                sw_body = n['inner'][1]
                for sub in sw_body.get('inner') or ():
                    if sub.get('kind') == 'CaseStmt':
                        cid = _eval_const_int(sub['inner'][0], enums)
                        complex_cases[cid] = _parse_complex_case(sub, enums, sys_pfx)

    return {
        'c_path': str(c_path),
        'c_sha256': _sha256(c_path),
        'sys_prefix': sys_pfx,
        'headers': headers,
        'macros': macros,
        'enums': enums,
        'num_modules': num_modules,
        'num_host_outputs': num_host_outputs,
        'bus_queue_cap': bus_queue_cap,
        'bus_pool_bytes': bus_pool_bytes,
        'bus_max_fields': bus_max_fields,
        'shared_arena_cap': shared_arena_cap,
        'mod_msg_route': mod_msg_route,
        'route_tbl': route_tbl,
        'complex_cases': complex_cases,
        'ring_checks': {
            'tdo_checks_kind0': tdo_checks_kind0,
            'tdo_calls_on_output': tdo_calls_on_output,
            'direct_out_guarded': direct_out_guarded,
            'overflow_guarded': overflow_guarded,
            'enqueue_wrap_mod': enqueue_wrap_mod,
            'enqueue_count_inc': enqueue_count_inc,
            'drain_loop_ok': drain_loop_ok,
            'dequeue_wrap_mod': dequeue_wrap_mod,
            'dequeue_count_dec': dequeue_count_dec,
            'pool_alloc_checked': pool_alloc_checked,
            'pool_release_ok': pool_release_ok,
            'pool_reset_empty_ok': pool_reset_empty_ok,
        },
        'functions_present': sorted(funcs.keys()),
    }
