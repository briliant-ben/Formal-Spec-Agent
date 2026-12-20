"""Fail-closed Clang-AST C99-subset frontend for IR-to-C translation validation.

Strictly generic across `c99-lib-v1` protocol modules: never imports
`codegen_lib.py` and never hardcodes protocol module names or rule answers.
Extracts typed Clang JSON ASTs directly from actual delivered C/header files
on disk, records build/ABI/preprocessor provenance, indexes every function in
the translation unit, and parses the scalar EFSM fragment into a normalized
typed representation ready for Lean 4 reification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any


SCHEMA = 'fsa-tv-frontend-v1'

ALLOWED_IMPLICIT_CAST_KINDS = frozenset({
    'LValueToRValue',
    'FunctionToPointerDecay',
    'BuiltinFnToFnPtr',
    'ArrayToPointerDecay',
    'NoOp',
    'IntegralCast',
    'NullToPointer',
})

SYSTEM_RUNTIME_EXTERNS = frozenset({
    'memset', 'memcpy', 'memmove', 'memcmp',
})

KNOWN_RUNTIME_HELPERS = frozenset({
    'fsa_val_int', 'fsa_val_bool', 'fsa_val_seq32', 'fsa_val_bytes',
    'fsa_val_str', 'fsa_val_str_id', 'fsa_min', 'fsa_sub_if_ge',
    'fsa_seq_dist', 'fsa_seq_add', 'fsa_seq_lt', 'fsa_seq_le',
    'fsa_seq_comparable', 'fsa_slice_make', 'fsa_rt_len_cap',
    'fsa_arena_make', 'fsa_arena_rewind', 'fsa_pk8', 'fsa_pk16', 'fsa_pk32',
    'fsa_add_carry32', 'fsa_add', 'fsa_sub', 'fsa_mul',
    'fsa_arena_alloc', 'fsa_arena_copy', 'fsa_slice_sub',
    'fsa_slice_at_or_zero', 'fsa_read_u16be', 'fsa_read_u32be',
    'fsa_slice_eq', 'fsa_concat', 'fsa_concatv', 'fsa_concat3', 'fsa_concat4',
    'fsa_pack8', 'fsa_pack16be', 'fsa_pack32be', 'fsa_checksum16',
    'fsa_checksum16v', 'fsa_buf_assign', 'fsa_zero_svars', 'fsa_valid_utf8',
    'fsa_norm_event_args', 'fsa_rt_ovf_slow',
    'fsa_rt_add', 'fsa_rt_sub', 'fsa_rt_mul',
    'fsa_rt_add_cert', 'fsa_rt_sub_cert', 'fsa_rt_mul_cert',
    'fsa_rt_slice', 'fsa_rt_at', 'fsa_rt_u16be', 'fsa_rt_u32be',
    'fsa_rt_cat', 'fsa_rt_cat3', 'fsa_rt_cat4', 'fsa_rt_catv',
    'fsa_rt_p8', 'fsa_rt_p16', 'fsa_rt_p32', 'fsa_rt_csum', 'fsa_rt_csumv',
    'fsa_rt_assign', 'fsa_rt_bvar_append', 'fsa_rt_pe_bytes',
})

TCB_AND_ASSUMPTIONS = [
    'C preprocessor (clang -E) macro expansion and header resolution match the compiled object.',
    'Clang frontend AST dump (clang -std=c99 -Xclang -ast-dump=json) faithfully reflects C99 typing and semantics.',
    'This Python AST translator maps Clang JSON nodes into typed Lean AST definitions without changing meaning.',
    'C compiler code generation (GCC/Clang -> machine code) is outside this C-source refinement proof.',
    'Callers satisfy C memory validity: non-overlapping valid pointers for m, saved_buf, arena, args, ev_norm, last_rule_out, and exclusive single-writer access during each call.',
    'Runtime helpers not yet discharged directly in Lean remain explicit contracted dependencies unless separately proved by Lean or CBMC/Frama-C.',
]


class TVFrontendError(ValueError):
    """Fail-closed error raised when C source lies outside the verified subset."""


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(path.read_bytes())


def _run(cmd: list[str], *, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False)


def _node_file(node: dict[str, Any], current_file: str | None) -> str | None:
    loc = node.get('loc') or {}
    if isinstance(loc, dict):
        if 'file' in loc:
            return loc['file']
        exp = loc.get('expansionLoc') or {}
        if isinstance(exp, dict) and 'file' in exp:
            return exp['file']
        sp = loc.get('spellingLoc') or {}
        if isinstance(sp, dict) and 'file' in sp:
            return sp['file']
    return current_file


def _loc_line(node: dict[str, Any], fallback: int | None = None) -> int | None:
    for src in (node.get('loc') or {}, (node.get('range') or {}).get('begin') or {}):
        if not isinstance(src, dict):
            continue
        if 'line' in src:
            return int(src['line'])
        exp = src.get('expansionLoc') or {}
        if isinstance(exp, dict) and 'line' in exp:
            return int(exp['line'])
        sp = src.get('spellingLoc') or {}
        if isinstance(sp, dict) and 'line' in sp:
            return int(sp['line'])
    return fallback


def _has_body(fn_node: dict[str, Any]) -> bool:
    return any(c.get('kind') == 'CompoundStmt' for c in fn_node.get('inner', []))


def _fn_body(fn_node: dict[str, Any]) -> dict[str, Any]:
    for c in fn_node.get('inner', []):
        if c.get('kind') == 'CompoundStmt':
            return c
    raise TVFrontendError(f"Function {fn_node.get('name')} has no CompoundStmt body")


def _strip_wrappers(node: dict[str, Any], *, allow_integral_cast: bool = True) -> dict[str, Any]:
    """Unwrap ParenExpr / benign ImplicitCastExpr while rejecting unmodeled casts."""
    cur = node
    while True:
        k = cur.get('kind')
        if k == 'ParenExpr':
            inner = cur.get('inner') or []
            if len(inner) != 1:
                raise TVFrontendError(f'Unexpected ParenExpr arity: {len(inner)}')
            cur = inner[0]
            continue
        if k == 'ImplicitCastExpr':
            ck = cur.get('castKind', '')
            if ck not in ALLOWED_IMPLICIT_CAST_KINDS:
                raise TVFrontendError(f'Unsupported implicit castKind: {ck}')
            if ck == 'IntegralCast' and not allow_integral_cast:
                break
            inner = cur.get('inner') or []
            if len(inner) != 1:
                raise TVFrontendError(f'Unexpected ImplicitCastExpr arity: {len(inner)}')
            cur = inner[0]
            continue
        if k == 'CStyleCastExpr':
            ck = cur.get('castKind', '')
            qt = (cur.get('type') or {}).get('qualType', '')
            allowed_qts = (
                'int', 'int64_t', 'uint32_t', 'uint16_t', 'uint8_t',
                'size_t', 'long', 'long long', 'unsigned int',
            )
            if ck == 'IntegralCast' and qt in allowed_qts:
                inner = cur.get('inner') or []
                if len(inner) != 1:
                    raise TVFrontendError(f'Unexpected CStyleCastExpr arity: {len(inner)}')
                cur = inner[0]
                continue
            raise TVFrontendError(f'Unsupported CStyleCastExpr: {ck} -> {qt}')
        break
    return cur


def _eval_const_int(node: dict[str, Any]) -> int:
    n = _strip_wrappers(node)
    k = n.get('kind')
    if k == 'IntegerLiteral':
        return int(n['value'])
    if k == 'UnaryOperator':
        op = n.get('opcode')
        sub = _eval_const_int(n['inner'][0])
        if op == '-':
            return -sub
        if op == '+':
            return sub
    if k == 'ConstantExpr':
        if 'value' in n:
            return int(n['value'])
        return _eval_const_int(n['inner'][0])
    raise TVFrontendError(f'Expected integer constant expression, got {k}')


def _parse_int_array(var_node: dict[str, Any]) -> list[int]:
    inits = var_node.get('inner') or []
    if len(inits) != 1 or inits[0].get('kind') != 'InitListExpr':
        raise TVFrontendError(f"Expected InitListExpr for constant array {var_node.get('name')}")
    return [_eval_const_int(item) for item in inits[0].get('inner', [])]


def _parse_int_matrix(var_node: dict[str, Any]) -> list[list[int]]:
    inits = var_node.get('inner') or []
    if len(inits) != 1 or inits[0].get('kind') != 'InitListExpr':
        raise TVFrontendError(f"Expected 2D InitListExpr for constant matrix {var_node.get('name')}")
    rows: list[list[int]] = []
    for row in inits[0].get('inner', []):
        if row.get('kind') != 'InitListExpr':
            raise TVFrontendError(f"Expected row InitListExpr in {var_node.get('name')}")
        rows.append([_eval_const_int(el) for el in row.get('inner', [])])
    return rows


def _extract_callee_name(call_node: dict[str, Any]) -> str:
    callee = _strip_wrappers(call_node['inner'][0])
    if callee.get('kind') != 'DeclRefExpr':
        raise TVFrontendError(f"Unsupported indirect/dynamic call callee kind: {callee.get('kind')}")
    ref = callee.get('referencedDecl') or {}
    name = ref.get('name') or ''
    if not name:
        raise TVFrontendError(f'Unresolved call callee: {call_node}')
    return name


def _collect_calls(node: dict[str, Any], out: set[str]) -> None:
    if not isinstance(node, dict):
        return
    if node.get('kind') == 'CallExpr':
        out.add(_extract_callee_name(node))
    for ch in node.get('inner') or []:
        _collect_calls(ch, out)


def _parse_expr(
    node: dict[str, Any],
    *,
    ctx_name: str,
    allowed_vars: set[str],
    raw_lines: list[str] | None = None,
) -> dict[str, Any]:
    """Translate a restricted Clang C99 expression AST into typed neutral IR."""
    n = _strip_wrappers(node)
    k = n.get('kind')

    if k == 'IntegerLiteral':
        val = int(n['value'])
        if not (-(2**63) <= val < 2**63):
            raise TVFrontendError(f'{ctx_name}: integer literal out of int64 range: {val}')
        return {'kind': 'int', 'value': val}

    if k == 'ConstantExpr':
        if 'value' in n:
            return {'kind': 'int', 'value': int(n['value'])}
        return _parse_expr(n['inner'][0], ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines)

    if k == 'DeclRefExpr':
        ref = n.get('referencedDecl') or {}
        name = ref.get('name') or ''
        if ref.get('kind') == 'EnumConstantDecl':
            raise TVFrontendError(f'{ctx_name}: unresolved enum constant {name}')
        if name not in allowed_vars:
            raise TVFrontendError(f'{ctx_name}: unsupported variable reference {name!r}')
        return {'kind': 'var', 'name': name}

    if k == 'ArraySubscriptExpr':
        base = _strip_wrappers(n['inner'][0])
        idx = _eval_const_int(n['inner'][1])
        if base.get('kind') == 'MemberExpr' and base.get('name') == 'v' and base.get('isArrow'):
            obj = _strip_wrappers(base['inner'][0])
            bname = (obj.get('referencedDecl') or {}).get('name')
            if obj.get('kind') == 'DeclRefExpr' and bname in allowed_vars:
                return {'kind': 'state_var', 'base': bname, 'slot': idx}
        raise TVFrontendError(f'{ctx_name}: unsupported array subscript')

    if k == 'MemberExpr':
        field_name = n.get('name')
        is_arrow = bool(n.get('isArrow'))
        obj = _strip_wrappers(n['inner'][0])
        if obj.get('kind') == 'DeclRefExpr':
            bname = (obj.get('referencedDecl') or {}).get('name')
            if bname in allowed_vars and is_arrow and field_name in ('state', 'now_ms', 'err'):
                return {'kind': 'field', 'base': bname, 'field': field_name, 'is_arrow': True}
        raise TVFrontendError(f'{ctx_name}: unsupported member access: {field_name}')

    if k == 'UnaryOperator':
        op = n.get('opcode')
        sub = n['inner'][0]
        if op == '!':
            return {
                'kind': 'unary',
                'op': 'not',
                'arg': _parse_expr(sub, ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines),
            }
        if op == '-':
            sub_e = _parse_expr(sub, ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines)
            if sub_e['kind'] == 'int':
                v = -sub_e['value']
                if not (-(2**63) <= v < 2**63):
                    raise TVFrontendError(f'{ctx_name}: negated literal out of int64 range: {v}')
                return {'kind': 'int', 'value': v}
            return {'kind': 'unary', 'op': 'neg', 'arg': sub_e}
        if op == '*':
            return {
                'kind': 'deref',
                'arg': _parse_expr(sub, ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines),
            }
        raise TVFrontendError(f'{ctx_name}: unsupported unary opcode {op!r}')

    if k == 'BinaryOperator':
        op = n.get('opcode')
        op_map = {
            '+': 'add', '-': 'sub', '*': 'mul',
            '==': 'eq', '!=': 'ne', '<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge',
            '&&': 'and', '||': 'or',
        }
        if op not in op_map:
            raise TVFrontendError(f'{ctx_name}: unsupported binary opcode {op!r}')
        lhs = _parse_expr(n['inner'][0], ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines)
        rhs = _parse_expr(n['inner'][1], ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines)
        return {'kind': 'binop', 'op': op_map[op], 'lhs': lhs, 'rhs': rhs}

    if k == 'ConditionalOperator':
        cond = _parse_expr(n['inner'][0], ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines)
        yes = _parse_expr(n['inner'][1], ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines)
        no = _parse_expr(n['inner'][2], ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines)
        return {'kind': 'ite', 'cond': cond, 'then': yes, 'else': no}

    if k == 'CallExpr':
        callee = _extract_callee_name(n)
        args = n['inner'][1:]
        arith_callees = (
            'fsa_rt_add', 'fsa_rt_sub', 'fsa_rt_mul',
            'fsa_rt_add_cert', 'fsa_rt_sub_cert', 'fsa_rt_mul_cert',
        )
        if callee in arith_callees:
            if len(args) != 3:
                raise TVFrontendError(f'{ctx_name}: unexpected arity {len(args)} for {callee}')
            rt_arg = _strip_wrappers(args[0])
            if rt_arg.get('kind') != 'DeclRefExpr' or (rt_arg.get('referencedDecl') or {}).get('name') not in allowed_vars:
                raise TVFrontendError(f'{ctx_name}: unsupported rt argument in {callee}')
            lhs = _parse_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines)
            rhs = _parse_expr(args[2], ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines)
            op = callee.replace('fsa_rt_', '').replace('_cert', '')
            cert_macro = callee.endswith('_cert')
            line_no = _loc_line(n, fallback=_loc_line(node))
            if not cert_macro and raw_lines and line_no and 1 <= line_no <= len(raw_lines):
                if re.search(rf'\bfsa_rt_{op}_cert\s*\(', raw_lines[line_no - 1]):
                    cert_macro = True
            return {
                'kind': 'rt_arith',
                'callee': callee,
                'op': op,
                'certified': cert_macro,
                'lhs': lhs,
                'rhs': rhs,
                'line': line_no,
            }
        raise TVFrontendError(f'{ctx_name}: unsupported call expression {callee!r}')

    raise TVFrontendError(f'{ctx_name}: unsupported AST expression kind {k!r}')


def _parse_assign_stmt(
    bin_node: dict[str, Any],
    *,
    ctx_name: str,
    allowed_vars: set[str],
    raw_lines: list[str] | None = None,
    fallback_line: int | None = None,
) -> dict[str, Any]:
    stmt_line = _loc_line(bin_node, fallback=fallback_line)
    lhs_raw = _strip_wrappers(bin_node['inner'][0], allow_integral_cast=False)
    rhs = _parse_expr(bin_node['inner'][1], ctx_name=ctx_name, allowed_vars=allowed_vars, raw_lines=raw_lines)
    if rhs.get('kind') == 'rt_arith' and not rhs.get('certified'):
        if stmt_line and raw_lines and 1 <= stmt_line <= len(raw_lines):
            if re.search(rf"\bfsa_rt_{rhs['op']}_cert\s*\(", raw_lines[stmt_line - 1]):
                rhs['certified'] = True
                rhs['line'] = stmt_line
        elif fallback_line and raw_lines and 1 <= fallback_line <= len(raw_lines):
            if re.search(rf"\bfsa_rt_{rhs['op']}_cert\s*\(", raw_lines[fallback_line - 1]):
                rhs['certified'] = True
                rhs['line'] = fallback_line
    if lhs_raw.get('kind') == 'ArraySubscriptExpr':
        base = _strip_wrappers(lhs_raw['inner'][0])
        slot = _eval_const_int(lhs_raw['inner'][1])
        if base.get('kind') == 'MemberExpr' and base.get('name') == 'v' and base.get('isArrow'):
            obj = _strip_wrappers(base['inner'][0])
            bname = (obj.get('referencedDecl') or {}).get('name')
            if bname in allowed_vars:
                return {'kind': 'set_svar', 'base': bname, 'slot': slot, 'value': rhs}
    if lhs_raw.get('kind') == 'MemberExpr' and lhs_raw.get('isArrow'):
        obj = _strip_wrappers(lhs_raw['inner'][0])
        bname = (obj.get('referencedDecl') or {}).get('name')
        fname = lhs_raw.get('name')
        if bname in allowed_vars and fname in ('state', 'now_ms'):
            return {'kind': 'set_field', 'base': bname, 'field': fname, 'value': rhs}
    raise TVFrontendError(f'{ctx_name}: unsupported assignment target')


def _extract_param_names(fn_node: dict[str, Any]) -> list[str]:
    return [c.get('name', '') for c in fn_node.get('inner', []) if c.get('kind') == 'ParmVarDecl']


def _parse_init_body(fn_node: dict[str, Any], raw_lines: list[str]) -> dict[str, Any]:
    """Parse `<pfx>_init` using actual parameter names (alpha-invariant)."""
    params = _extract_param_names(fn_node)
    if len(params) != 1 or not params[0]:
        raise TVFrontendError(f'init: expected 1 named parameter, got {params}')
    m_name = params[0]
    body = _fn_body(fn_node)
    allowed = {m_name}
    has_null_check = False
    has_memset = False
    assigns: list[dict[str, Any]] = []
    calls_check_inv = False
    rt_var: str | None = None
    err_var: str | None = None

    for st in body.get('inner', []):
        sk = st.get('kind')
        if sk == 'DeclStmt':
            for d in st.get('inner', []):
                if d.get('kind') == 'VarDecl':
                    dn = d.get('name') or ''
                    qt = (d.get('type') or {}).get('qualType', '')
                    if qt == 'int' and err_var is None:
                        err_var = dn
                    elif 'fsa_rt_ctx_t' in qt and '*' in qt:
                        rt_var = dn
                        allowed.add(dn)
            continue
        if sk == 'IfStmt':
            cond = _strip_wrappers(st['inner'][0])
            if cond.get('kind') == 'UnaryOperator' and cond.get('opcode') == '!':
                sub = _strip_wrappers(cond['inner'][0])
                if sub.get('kind') == 'DeclRefExpr' and (sub.get('referencedDecl') or {}).get('name') == m_name:
                    has_null_check = True
                    continue
            if cond.get('kind') == 'DeclRefExpr' and (cond.get('referencedDecl') or {}).get('name') == err_var:
                continue
            raise TVFrontendError(f'init: unexpected IfStmt condition {cond.get("kind")}')
        if sk == 'CallExpr':
            cn = _extract_callee_name(st)
            if cn == 'memset':
                has_memset = True
                continue
            raise TVFrontendError(f'init: unexpected CallExpr {cn}')
        if sk == 'BinaryOperator' and st.get('opcode') == '=':
            assigns.append(_parse_assign_stmt(st, ctx_name='init', allowed_vars=allowed, raw_lines=raw_lines))
            continue
        if sk == 'ReturnStmt':
            ret_calls: set[str] = set()
            _collect_calls(st, ret_calls)
            if any(c.endswith('_check_invariants') for c in ret_calls):
                calls_check_inv = True
            continue
        if sk == 'CStyleCastExpr':
            continue
        raise TVFrontendError(f'init: unsupported statement kind {sk}')
    if not has_null_check or not has_memset:
        raise TVFrontendError('init: missing required null check or memset(m, 0, sizeof(*m))')
    # Normalize machine base name to 'm' for Lean reification (alpha-renaming safe).
    for a in assigns:
        a['base'] = 'm'
    return {
        'has_null_check': has_null_check,
        'has_memset': has_memset,
        'assignments': assigns,
        'calls_check_invariants': calls_check_inv,
    }


def _normalize_var_bases(expr: dict[str, Any], m_name: str, ev_name: str | None = None) -> dict[str, Any]:
    out = dict(expr)
    k = out.get('kind')
    if k in ('state_var', 'field') and out.get('base') == m_name:
        out['base'] = 'm'
    if ev_name and k in ('state_var', 'field') and out.get('base') == ev_name:
        out['base'] = 'ev'
    for key in ('arg', 'lhs', 'rhs', 'cond', 'then', 'else'):
        if key in out and isinstance(out[key], dict):
            out[key] = _normalize_var_bases(out[key], m_name, ev_name)
    return out


def _parse_check_inv_err_body(fn_node: dict[str, Any], raw_lines: list[str]) -> list[dict[str, Any]]:
    params = _extract_param_names(fn_node)
    if len(params) != 2:
        raise TVFrontendError(f'check_inv_err: expected 2 parameters, got {params}')
    m_name, rt_name = params[0], params[1]
    allowed = {m_name, rt_name}
    checks: list[dict[str, Any]] = []
    for st in _fn_body(fn_node).get('inner', []):
        sk = st.get('kind')
        if sk in ('DeclStmt', 'CStyleCastExpr', 'ReturnStmt'):
            continue
        if sk == 'IfStmt':
            cond = _strip_wrappers(st['inner'][0])
            if cond.get('kind') == 'UnaryOperator' and cond.get('opcode') == '!':
                inner_expr = _parse_expr(cond['inner'][0], ctx_name='check_inv_err', allowed_vars=allowed, raw_lines=raw_lines)
                checks.append(_normalize_var_bases(inner_expr, m_name))
                continue
            if cond.get('kind') == 'UnaryOperator' and cond.get('opcode') == '*':
                continue
        raise TVFrontendError(f'check_inv_err: unsupported statement kind {sk}')
    return checks


def _parse_switch_cases(body: dict[str, Any], *, ctx_name: str) -> tuple[list[tuple[int, dict[str, Any]]], bool]:
    switch_node = None
    for st in body.get('inner', []):
        if st.get('kind') == 'SwitchStmt':
            switch_node = st
            break
    if switch_node is None:
        raise TVFrontendError(f'{ctx_name}: expected SwitchStmt')
    sw_body = switch_node['inner'][1]
    if sw_body.get('kind') != 'CompoundStmt':
        raise TVFrontendError(f'{ctx_name}: expected CompoundStmt inside SwitchStmt')
    cases: list[tuple[int, dict[str, Any]]] = []
    has_default = False
    in_default = False
    for item in sw_body.get('inner', []):
        ik = item.get('kind')
        if ik == 'CaseStmt':
            in_default = False
            idx = _eval_const_int(item['inner'][0])
            stmt = item['inner'][1]
            cases.append((idx, stmt))
        elif ik == 'BreakStmt':
            continue
        elif ik == 'DefaultStmt':
            has_default = True
            in_default = True
        elif in_default and ik == 'ReturnStmt':
            continue
        else:
            raise TVFrontendError(f'{ctx_name}: unexpected switch item {ik}')
    return cases, has_default


def _parse_eval_guard_body(fn_node: dict[str, Any], raw_lines: list[str]) -> dict[str, Any]:
    params = _extract_param_names(fn_node)
    if len(params) != 4:
        raise TVFrontendError(f'eval_guard: expected 4 parameters, got {params}')
    m_name, ev_name, rt_name = params[0], params[1], params[2]
    allowed = {m_name, ev_name, rt_name}
    cases, has_default = _parse_switch_cases(_fn_body(fn_node), ctx_name='eval_guard')
    guards: dict[int, dict[str, Any]] = {}
    for idx, stmt in cases:
        if stmt.get('kind') != 'ReturnStmt':
            raise TVFrontendError(f'eval_guard case {idx}: expected ReturnStmt')
        ret_expr = _strip_wrappers(stmt['inner'][0])
        if ret_expr.get('kind') == 'BinaryOperator' and ret_expr.get('opcode') == '!=':
            rhs = _eval_const_int(ret_expr['inner'][1])
            if rhs != 0:
                raise TVFrontendError(f'eval_guard case {idx}: expected != 0 normalization')
            expr = _parse_expr(ret_expr['inner'][0], ctx_name=f'eval_guard[{idx}]', allowed_vars=allowed, raw_lines=raw_lines)
        else:
            expr = _parse_expr(ret_expr, ctx_name=f'eval_guard[{idx}]', allowed_vars=allowed, raw_lines=raw_lines)
        guards[idx] = _normalize_var_bases(expr, m_name, ev_name)
    return {'guards': guards, 'has_default_false': has_default}


def _parse_run_action_body(fn_node: dict[str, Any], raw_lines: list[str]) -> dict[str, Any]:
    params = _extract_param_names(fn_node)
    if len(params) != 7:
        raise TVFrontendError(f'run_action: expected 7 parameters, got {params}')
    m_name, ev_name, next_st_name, rt_name = params[0], params[1], params[3], params[6]
    allowed = {m_name, ev_name, next_st_name, rt_name}
    body = _fn_body(fn_node)
    cases, has_default = _parse_switch_cases(body, ctx_name='run_action')
    actions: dict[int, list[dict[str, Any]]] = {}
    cert_sites: list[dict[str, Any]] = []
    for idx, stmt in cases:
        if stmt.get('kind') != 'CompoundStmt':
            raise TVFrontendError(f'run_action case {idx}: expected CompoundStmt')
        case_line = _loc_line(stmt)
        stmts: list[dict[str, Any]] = []
        for s in stmt.get('inner', []):
            sk = s.get('kind')
            if sk == 'BreakStmt':
                continue
            if sk == 'BinaryOperator' and s.get('opcode') == '=':
                s_line = _loc_line(s, fallback=case_line)
                parsed = _parse_assign_stmt(
                    s, ctx_name=f'run_action[{idx}]', allowed_vars=allowed,
                    raw_lines=raw_lines, fallback_line=s_line,
                )
                parsed['base'] = 'm'
                parsed['value'] = _normalize_var_bases(parsed['value'], m_name, ev_name)
                stmts.append(parsed)
                val = parsed['value']
                if val.get('kind') == 'rt_arith' and val.get('certified'):
                    cert_sites.append({
                        'aidx': idx,
                        'stmt_index': len(stmts) - 1,
                        'target_slot': parsed.get('slot'),
                        'callee': val['callee'],
                        'op': val['op'],
                        'lhs': val['lhs'],
                        'rhs': val['rhs'],
                        'line': val.get('line'),
                    })
                continue
            raise TVFrontendError(f'run_action case {idx}: unsupported statement kind {sk}')
        actions[idx] = stmts
    sets_state = False
    for st in body.get('inner', []):
        if st.get('kind') == 'BinaryOperator' and st.get('opcode') == '=':
            lhs = _strip_wrappers(st['inner'][0], allow_integral_cast=False)
            rhs = _strip_wrappers(st['inner'][1])
            if (lhs.get('kind') == 'MemberExpr' and lhs.get('name') == 'state'
                    and rhs.get('kind') == 'DeclRefExpr'
                    and (rhs.get('referencedDecl') or {}).get('name') == next_st_name):
                sets_state = True
    return {
        'actions': actions,
        'has_default_error': has_default,
        'sets_next_state': sets_state,
        'cert_sites': cert_sites,
    }


def _scan_raw_cert_calls(c_path: Path) -> list[dict[str, Any]]:
    """Independently scan delivered `.c` text for `fsa_rt_*_cert(` call sites."""
    text = c_path.read_text(encoding='utf-8')
    hits: list[dict[str, Any]] = []
    pat = re.compile(r'\bfsa_rt_(add|sub|mul)_cert\s*\(')
    for lineno, line in enumerate(text.splitlines(), start=1):
        stripped = line.strip()
        if stripped.startswith('//') or stripped.startswith('/*') or stripped.startswith('*'):
            continue
        for m in pat.finditer(line):
            hits.append({
                'line': lineno,
                'op': m.group(1),
                'macro': m.group(0).rstrip('( \t'),
                'text': stripped,
            })
    return hits


def _extract_macros(
    clang: str,
    c_path: Path,
    cflags: list[str],
    prefix: str,
) -> dict[str, int | str]:
    pfx_u = prefix.upper()
    keys = [
        'FSA_SYSTEM_MODULE',
        'FSA_RUNTIME_SHARED',
        'FSA_STRICT',
        f'{pfx_u}_BYTE_CAP',
        f'{pfx_u}_STEP_SCRATCH_BYTES',
        f'{pfx_u}_NUM_STATES',
        f'{pfx_u}_NUM_SCALAR_VARS',
        f'{pfx_u}_NUM_BYTE_VARS',
        f'{pfx_u}_NUM_EVENTS',
        f'{pfx_u}_NUM_TIMERS',
        f'{pfx_u}_NUM_MESSAGES',
        f'{pfx_u}_NUM_STRINGS',
        f'{pfx_u}_NUM_RULES',
        f'{pfx_u}_CHECK_CONFLICTS',
        f'{pfx_u}_ATOMIC_ROLLBACK',
        f'{pfx_u}_CHECK_INVARIANTS',
        f'{pfx_u}_GUARD_MEMO_COUNT',
        'FSA_RT_INLINE_OVF',
        'FSA_RT_INLINE_MUL',
    ]
    src_lines = [f'#include "{c_path.with_suffix(".h").name}"', '/* PROBE */']
    for idx, k in enumerate(keys):
        src_lines.append(f'#ifdef {k}')
        src_lines.append(f'__FSA_MACRO__ {idx} = {k}')
        src_lines.append('#else')
        src_lines.append(f'__FSA_MACRO__ {idx} = UNDEFINED')
        src_lines.append('#endif')
    probe_src = '\n'.join(src_lines) + '\n'
    proc = subprocess.run(
        [clang, '-std=c99', '-E', '-P', *cflags, '-x', 'c', '-'],
        input=probe_src,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise TVFrontendError(f'Macro probe failed:\n{proc.stderr}')
    out: dict[str, int | str] = {}
    for line in proc.stdout.splitlines():
        m = re.match(r'^__FSA_MACRO__\s+([0-9]+)\s*=\s*(.+?)\s*$', line)
        if not m:
            continue
        k = keys[int(m.group(1))]
        raw = m.group(2)
        if raw == 'UNDEFINED':
            out[k] = 'UNDEFINED'
        elif re.fullmatch(r'-?[0-9]+[UuLl]*', raw):
            out[k] = int(re.sub(r'[UuLl]+$', '', raw))
        else:
            out[k] = raw
    return out


def _detect_abi_widths(clang: str, cflags: list[str]) -> dict[str, Any]:
    proc = subprocess.run(
        [clang, '-std=c99', *cflags, '-dM', '-E', '-x', 'c', '-'],
        input='#include <stddef.h>\n#include <stdint.h>\n',
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise TVFrontendError(f'ABI macro probe failed:\n{proc.stderr}')
    defs: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        m = re.match(r'^#define\s+([A-Za-z0-9_]+)\s+(.*)$', line)
        if m:
            defs[m.group(1)] = m.group(2).strip()

    def _as_int(name: str) -> int | None:
        v = defs.get(name)
        if v is None:
            return None
        try:
            return int(v)
        except ValueError:
            return None

    return {
        'sizeof_int': _as_int('__SIZEOF_INT__'),
        'sizeof_long': _as_int('__SIZEOF_LONG__'),
        'sizeof_long_long': _as_int('__SIZEOF_LONG_LONG__'),
        'sizeof_size_t': _as_int('__SIZEOF_SIZE_T__'),
        'sizeof_pointer': _as_int('__SIZEOF_POINTER__'),
        'sizeof_int64_t': 8 if defs.get('__INT64_TYPE__') in ('long', 'long long', 'long int', 'long long int') else None,
        'byte_order': defs.get('__BYTE_ORDER__'),
        'int64_type': defs.get('__INT64_TYPE__'),
    }


def _check_dispatch_helpers(fn_defs: dict[str, tuple[dict[str, Any], str]], pfx: str, raw_text: str) -> dict[str, Any]:
    """Verify structural invariants of scalar scheduler functions via Clang AST."""
    def _must(name: str) -> dict[str, Any]:
        if name not in fn_defs:
            raise TVFrontendError(f'Missing required module function: {name}')
        return _fn_body(fn_defs[name][0])

    nd_body = _must(f'{pfx}next_due_ms')
    nd_stmts = [s for s in nd_body.get('inner', []) if s.get('kind') == 'ReturnStmt']
    nd_const = None
    if len(nd_stmts) == 1:
        nd_const = _eval_const_int(nd_stmts[0]['inner'][0])

    adv_one_calls: set[str] = set()
    _collect_calls(_must(f'{pfx}advance_one'), adv_one_calls)
    adv_calls: set[str] = set()
    _collect_calls(_must(f'{pfx}advance'), adv_calls)
    bkt_calls: set[str] = set()
    _collect_calls(_must(f'{pfx}eval_bucket'), bkt_calls)
    fire_calls: set[str] = set()
    _collect_calls(_must(f'{pfx}fire'), fire_calls)
    step_calls: set[str] = set()
    _collect_calls(_must(f'{pfx}step_ws'), step_calls)
    tick_calls: set[str] = set()
    _collect_calls(_must(f'{pfx}tick_one_ws'), tick_calls)

    # Confirm advance_one checks `at_ms < m->now_ms` and sets `m->now_ms = at_ms`.
    adv_one_body = _must(f'{pfx}advance_one')
    adv_has_mono_check = False
    adv_sets_now = False
    for st in adv_one_body.get('inner', []):
        if st.get('kind') == 'IfStmt':
            cond = _strip_wrappers(st['inner'][0])
            if cond.get('kind') == 'BinaryOperator' and cond.get('opcode') == '<':
                adv_has_mono_check = True
        if st.get('kind') == 'BinaryOperator' and st.get('opcode') == '=':
            lhs = _strip_wrappers(st['inner'][0], allow_integral_cast=False)
            if lhs.get('kind') == 'MemberExpr' and lhs.get('name') == 'now_ms':
                adv_sets_now = True

    return {
        'next_due_ms_const': nd_const,
        'advance_one_has_mono_check': adv_has_mono_check,
        'advance_one_sets_now_ms': adv_sets_now,
        'advance_calls': sorted(adv_calls),
        'eval_bucket_calls': sorted(bkt_calls),
        'fire_calls': sorted(fire_calls),
        'step_ws_calls': sorted(step_calls),
        'tick_one_ws_calls': sorted(tick_calls),
        'step_ws_has_fail_label': 'fail:' in raw_text,
    }


def parse_c_module(
    c_source: Path,
    *,
    include_dirs: list[Path] | None = None,
    defines: list[str] | None = None,
    undefines: list[str] | None = None,
    clang: str = 'clang',
    prefix: str | None = None,
    require_scalar_subset: bool = False,
) -> dict[str, Any]:
    """Independently parse a delivered C99 module via Clang JSON AST and return provenance + IR."""
    c_path = Path(c_source).resolve()
    if not c_path.is_file():
        raise TVFrontendError(f'Missing C source file: {c_path}')
    inferred_prefix = prefix or c_path.stem
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', inferred_prefix):
        raise TVFrontendError(f'Invalid C prefix: {inferred_prefix!r}')

    inc_dirs = [Path(d).resolve() for d in (include_dirs or [c_path.parent])]
    cflags: list[str] = []
    for d in inc_dirs:
        cflags.extend(['-I', str(d)])
    for df in (defines or []):
        cflags.extend(['-D', df])
    for uf in (undefines or []):
        cflags.extend(['-U', uf])

    ver_proc = _run([clang, '--version'])
    if ver_proc.returncode != 0:
        raise TVFrontendError(f'Clang unavailable ({clang}): {ver_proc.stderr}')
    clang_version = ver_proc.stdout.splitlines()[0].strip() if ver_proc.stdout else 'unknown'
    target_match = re.search(r'^Target:\s*(.+)$', ver_proc.stdout, re.MULTILINE)
    target_triple = target_match.group(1).strip() if target_match else 'unknown'

    # 1. Preprocessed source & SHA-256
    pp_proc = _run([clang, '-std=c99', '-E', *cflags, str(c_path)])
    if pp_proc.returncode != 0:
        raise TVFrontendError(f'Clang preprocess failed for {c_path.name}:\n{pp_proc.stderr}')
    preprocessed_sha256 = _sha256_bytes(pp_proc.stdout.encode('utf-8'))

    # 2. Exact header dependency list + SHA-256
    dep_proc = _run([clang, '-std=c99', '-M', *cflags, str(c_path)])
    if dep_proc.returncode != 0:
        raise TVFrontendError(f'Clang dependency scan failed for {c_path.name}:\n{dep_proc.stderr}')
    dep_text = re.sub(r'\\\r?\n', ' ', dep_proc.stdout)
    dep_tokens = dep_text.split(':', 1)[-1].split()
    headers: dict[str, str] = {}
    for tok in sorted(set(dep_tokens)):
        hp = Path(tok).resolve()
        if hp == c_path:
            continue
        if hp.is_file():
            headers[str(hp)] = _sha256_file(hp)

    # 3. Active macros & ABI widths
    macros = _extract_macros(clang, c_path, cflags, inferred_prefix)
    abi = _detect_abi_widths(clang, cflags)

    # 4. Typed JSON AST dump
    ast_proc = _run([clang, '-std=c99', '-fsyntax-only', '-Xclang', '-ast-dump=json', *cflags, str(c_path)])
    if ast_proc.returncode != 0:
        raise TVFrontendError(f'Clang AST dump failed for {c_path.name}:\n{ast_proc.stderr}')
    tu = json.loads(ast_proc.stdout)
    if tu.get('kind') != 'TranslationUnitDecl':
        raise TVFrontendError(f'Unexpected Clang AST root: {tu.get("kind")}')

    cur_file: str | None = None
    fn_defs: dict[str, tuple[dict[str, Any], str]] = {}
    var_decls: dict[str, tuple[dict[str, Any], str]] = {}
    machine_struct: dict[str, Any] | None = None
    target_h_name = f'{inferred_prefix}.h'
    raw_text = c_path.read_text(encoding='utf-8')
    raw_lines = raw_text.splitlines()

    for node in tu.get('inner', []):
        cur_file = _node_file(node, cur_file)
        nk = node.get('kind')
        name = node.get('name') or ''
        in_module = bool(cur_file and Path(cur_file).resolve() == c_path)
        in_module_h = bool(cur_file and Path(cur_file).name == target_h_name)
        in_rt_h = bool(cur_file and Path(cur_file).name == 'fsa_lib_runtime.h')
        if nk == 'RecordDecl' and name == f'{inferred_prefix}_machine' and in_module_h:
            fields = []
            for fnode in node.get('inner', []):
                if fnode.get('kind') == 'FieldDecl':
                    fields.append({
                        'name': fnode.get('name'),
                        'type': (fnode.get('type') or {}).get('qualType'),
                    })
            machine_struct = {'name': name, 'fields': fields}
        elif nk == 'FunctionDecl' and name and _has_body(node):
            if in_module or in_module_h or in_rt_h:
                fn_defs[name] = (node, cur_file or '')
        elif nk == 'VarDecl' and name and in_module:
            var_decls[name] = (node, cur_file or '')

    pfx_prefix = f'{inferred_prefix}_'
    expected_entries = {
        f'{pfx_prefix}init',
        f'{pfx_prefix}next_due_ms',
        f'{pfx_prefix}step_ws',
        f'{pfx_prefix}tick_one_ws',
    }
    standalone_entries = {
        f'{pfx_prefix}step_with_arena',
        f'{pfx_prefix}step',
        f'{pfx_prefix}tick',
        f'{pfx_prefix}tick_one',
        f'{pfx_prefix}string_literal',
    }
    function_index: list[dict[str, Any]] = []
    unknown_calls: list[dict[str, str]] = []

    for fname in sorted(fn_defs):
        fnode, ffile = fn_defs[fname]
        callees: set[str] = set()
        _collect_calls(_fn_body(fnode), callees)
        if Path(ffile).resolve() == c_path:
            if fname in expected_entries or fname in standalone_entries or fname == f'{pfx_prefix}check_invariants':
                role = 'c_module_entry'
            else:
                role = 'c_module_helper'
        elif Path(ffile).name == 'fsa_lib_runtime.h':
            role = 'runtime_helper'
        else:
            role = 'out_of_scope'
        if role in ('c_module_entry', 'c_module_helper'):
            for cal in sorted(callees):
                if (cal in fn_defs or cal.startswith(pfx_prefix)
                        or cal in KNOWN_RUNTIME_HELPERS or cal in SYSTEM_RUNTIME_EXTERNS):
                    continue
                unknown_calls.append({'caller': fname, 'callee': cal})
        function_index.append({
            'name': fname,
            'file': Path(ffile).name,
            'role': role,
            'has_body': True,
            'callees': sorted(callees),
        })

    if unknown_calls:
        raise TVFrontendError(f'Unknown/unresolved calls in {c_path.name}: {unknown_calls}')

    raw_cert_calls = _scan_raw_cert_calls(c_path)

    tables: dict[str, Any] = {}
    for suffix in (
        'event_origin', 'event_nfields',
        'rule_gidx', 'rule_aidx', 'rule_to_state',
        'bkt_rules', 'bkt_off', 'bkt_len',
    ):
        tname = f'{pfx_prefix}{suffix}'
        if tname in var_decls:
            tables[suffix] = _parse_int_array(var_decls[tname][0])
    for suffix in ('event_kinds', 'se_bkt'):
        tname = f'{pfx_prefix}{suffix}'
        if tname in var_decls:
            tables[suffix] = _parse_int_matrix(var_decls[tname][0])

    num_bvars = macros.get(f'{inferred_prefix.upper()}_NUM_BYTE_VARS', -1)
    num_timers = macros.get(f'{inferred_prefix.upper()}_NUM_TIMERS', -1)
    num_msgs = macros.get(f'{inferred_prefix.upper()}_NUM_MESSAGES', -1)
    is_scalar_subset = (num_bvars == 0 and num_timers == 0 and num_msgs == 0)

    parsed_bodies: dict[str, Any] | None = None
    dispatch_info: dict[str, Any] | None = None
    if is_scalar_subset or require_scalar_subset:
        if not is_scalar_subset:
            raise TVFrontendError(
                f'{c_path.name} is outside scalar subset: byte_vars={num_bvars}, timers={num_timers}, messages={num_msgs}'
            )
        parsed_bodies = {
            'init': _parse_init_body(fn_defs[f'{pfx_prefix}init'][0], raw_lines),
            'check_inv_err': (
                _parse_check_inv_err_body(fn_defs[f'{pfx_prefix}check_inv_err'][0], raw_lines)
                if f'{pfx_prefix}check_inv_err' in fn_defs else None
            ),
            'eval_guard': _parse_eval_guard_body(fn_defs[f'{pfx_prefix}eval_guard'][0], raw_lines),
            'run_action': _parse_run_action_body(fn_defs[f'{pfx_prefix}run_action'][0], raw_lines),
        }
        dispatch_info = _check_dispatch_helpers(fn_defs, pfx_prefix, raw_text)
        if len(raw_cert_calls) != len(parsed_bodies['run_action']['cert_sites']):
            raise TVFrontendError(
                f'Cert call site mismatch in {c_path.name}: raw={len(raw_cert_calls)} vs ast={len(parsed_bodies["run_action"]["cert_sites"])}'
            )

    return {
        'schema': SCHEMA,
        'module_prefix': inferred_prefix,
        'source_file': str(c_path),
        'source_sha256': _sha256_file(c_path),
        'preprocessed_sha256': preprocessed_sha256,
        'headers': headers,
        'build_config': {
            'clang': clang,
            'clang_version': clang_version,
            'target_triple': target_triple,
            'include_dirs': [str(d) for d in inc_dirs],
            'defines': list(defines or []),
            'undefines': list(undefines or []),
            'abi': abi,
            'macros': macros,
        },
        'machine_struct': machine_struct,
        'is_scalar_subset': is_scalar_subset,
        'tables': tables,
        'function_index': function_index,
        'raw_cert_calls': raw_cert_calls,
        'parsed_bodies': parsed_bodies,
        'dispatch_info': dispatch_info,
        'tcb_and_assumptions': TCB_AND_ASSUMPTIONS,
    }


def parse_runtime_subset_defs(
    runtime_header: Path,
    *,
    include_dirs: list[Path] | None = None,
    defines: list[str] | None = None,
    clang: str = 'clang',
) -> dict[str, Any]:
    """Dump and verify exact runtime helper function bodies from actual `fsa_lib_runtime.h`."""
    rt_path = Path(runtime_header).resolve()
    if not rt_path.is_file():
        raise TVFrontendError(f'Missing runtime header: {rt_path}')
    cflags = ['-I', str(rt_path.parent)]
    for d in (include_dirs or []):
        cflags.extend(['-I', str(Path(d).resolve())])
    for df in (defines or []):
        cflags.extend(['-D', df])
    probe = f'#define FSA_RUNTIME_SHARED 1\n#define FSA_RUNTIME_IMPLEMENTATION 1\n#include "{rt_path.name}"\n'
    proc = subprocess.run(
        [clang, '-std=c99', '-fsyntax-only', '-Xclang', '-ast-dump=json', *cflags, '-x', 'c', '-'],
        input=probe,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise TVFrontendError(f'Runtime AST dump failed:\n{proc.stderr}')
    tu = json.loads(proc.stdout)
    target_fns = {
        'fsa_add', 'fsa_sub', 'fsa_mul',
        'fsa_rt_ovf_slow', 'fsa_rt_add', 'fsa_rt_sub',
        'fsa_rt_add_cert', 'fsa_rt_sub_cert',
        'fsa_norm_event_args', 'fsa_arena_rewind',
    }
    found: dict[str, dict[str, Any]] = {}
    cur_file: str | None = None
    for node in tu.get('inner', []):
        cur_file = _node_file(node, cur_file)
        if node.get('kind') == 'FunctionDecl' and node.get('name') in target_fns and _has_body(node):
            fname = node['name']
            callees: set[str] = set()
            _collect_calls(_fn_body(node), callees)
            found[fname] = {
                'name': fname,
                'file': Path(cur_file).name if cur_file else rt_path.name,
                'callees': sorted(callees),
                'has_builtin_overflow': any(c.startswith('__builtin_') for c in callees),
            }
    return {
        'runtime_header': str(rt_path),
        'runtime_sha256': _sha256_file(rt_path),
        'defines': list(defines or []),
        'functions': found,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('c_source', type=Path)
    parser.add_argument('--include-dir', '-I', action='append', type=Path, default=[])
    parser.add_argument('--define', '-D', action='append', default=[])
    parser.add_argument('--undefine', '-U', action='append', default=[])
    parser.add_argument('--clang', default='clang')
    parser.add_argument('--prefix', default=None)
    parser.add_argument('--require-scalar-subset', action='store_true')
    parser.add_argument('--out', type=Path, default=None)
    args = parser.parse_args(argv)
    try:
        res = parse_c_module(
            args.c_source,
            include_dirs=args.include_dir or None,
            defines=args.define,
            undefines=args.undefine,
            clang=args.clang,
            prefix=args.prefix,
            require_scalar_subset=args.require_scalar_subset,
        )
        text = json.dumps(res, indent=2) + '\n'
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(text, encoding='utf-8')
        else:
            sys.stdout.write(text)
        return 0
    except (TVFrontendError, ValueError, OSError) as exc:
        print(json.dumps({'schema': SCHEMA, 'status': 'rejected', 'reason': str(exc)}), file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
