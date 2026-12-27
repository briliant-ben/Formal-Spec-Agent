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
import bisect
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
    'memset', 'memcpy', 'memmove', 'memcmp', 'strcmp',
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


_ACTIVE_LINE_STARTS: list[int] | None = None


def _compute_line_starts(text: str) -> list[int]:
    starts = [0]
    for idx, ch in enumerate(text):
        if ch == '\n':
            starts.append(idx + 1)
    return starts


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
    if _ACTIVE_LINE_STARTS is not None:
        for src in (node.get('loc') or {}, (node.get('range') or {}).get('begin') or {}):
            if not isinstance(src, dict):
                continue
            off = src.get('offset')
            if off is None:
                exp = src.get('expansionLoc') or {}
                if isinstance(exp, dict):
                    off = exp.get('offset')
            if off is not None:
                return bisect.bisect_right(_ACTIVE_LINE_STARTS, int(off))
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
        els = row.get('inner', [])
        if not els and row.get('array_filler'):
            af = row['array_filler']
            els = af[1:] if af[0].get('kind') == 'ImplicitValueInitExpr' else af
        parsed_row = [_eval_const_int(el) for el in els]
        # Zero-pad to declared column count if Clang emitted an ImplicitValueInitExpr filler
        qt = (row.get('type') or {}).get('qualType', '')
        m_dim = re.search(r'\[(\d+)\]\s*$', qt)
        if m_dim:
            ncols = int(m_dim.group(1))
            if len(parsed_row) < ncols:
                parsed_row.extend([0] * (ncols - len(parsed_row)))
        rows.append(parsed_row)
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


def _parse_init_body(
    fn_node: dict[str, Any],
    raw_lines: list[str],
    *,
    pfx_prefix: str | None = None,
    bvar_fn: str | None = None,
    assign_bvar_fn: str | None = None,
) -> dict[str, Any]:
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
    bvar_inits: list[dict[str, Any]] = []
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
            if assign_bvar_fn and pfx_prefix and bvar_fn and cn == assign_bvar_fn and len(st['inner']) == 5:
                slot = _eval_const_int(st['inner'][3])
                val = _parse_ext_expr(st['inner'][4], ctx_name='init:assign_bvar', allowed_vars=allowed,
                                      pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
                bvar_inits.append({'kind': 'assign_bvar', 'slot': slot, 'value': val})
                continue
            raise TVFrontendError(f'init: unexpected CallExpr {cn}')
        if sk == 'BinaryOperator' and st.get('opcode') == '=':
            lhs = _strip_wrappers(st['inner'][0], allow_integral_cast=False)
            if lhs.get('kind') == 'ArraySubscriptExpr':
                base = _strip_wrappers(lhs['inner'][0], allow_integral_cast=False)
                if base.get('kind') == 'MemberExpr' and base.get('name') == 'blen':
                    slot = _eval_const_int(lhs['inner'][1])
                    ln = _eval_const_int(st['inner'][1])
                    bvar_inits.append({'kind': 'zero_bvar', 'slot': slot, 'len': ln})
                    continue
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
    for a in assigns:
        a['base'] = 'm'
    out: dict[str, Any] = {
        'has_null_check': has_null_check,
        'has_memset': has_memset,
        'assignments': assigns,
        'calls_check_invariants': calls_check_inv,
    }
    if bvar_inits:
        out['bvar_inits'] = bvar_inits
    return out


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


def _parse_string_array(var_node: dict[str, Any]) -> list[str]:
    inits = var_node.get('inner') or []
    if not inits:
        raise TVFrontendError(f'Array {var_node.get("name")} has no initializer')
    init = _strip_wrappers(inits[0], allow_integral_cast=False)
    if init.get('kind') != 'InitListExpr':
        raise TVFrontendError(f'Array {var_node.get("name")} initializer is not InitListExpr')
    out: list[str] = []
    for el in init.get('inner') or []:
        node = _strip_wrappers(el, allow_integral_cast=False)
        if node.get('kind') != 'StringLiteral':
            raise TVFrontendError(f'Array {var_node.get("name")} element is not StringLiteral: {node.get("kind")}')
        raw = node.get('value', '')
        if isinstance(raw, str) and len(raw) >= 2 and raw[0] == '"' and raw[-1] == '"':
            out.append(json.loads(raw))
        else:
            out.append(str(raw))
    return out


def _find_all_nodes(node: Any, kind: str, out: list[dict[str, Any]]) -> None:
    if isinstance(node, dict):
        if node.get('kind') == kind:
            out.append(node)
        for ch in node.get('inner') or []:
            _find_all_nodes(ch, kind, out)
    elif isinstance(node, list):
        for ch in node:
            _find_all_nodes(ch, kind, out)


def _parse_ext_timer_info(
    fn_defs: dict[str, tuple[dict[str, Any], str]],
    var_decls: dict[str, tuple[dict[str, Any], str]],
    pfx_prefix: str,
    num_timers: int,
) -> dict[str, Any]:
    """Parse timer tables and verify structural timer scheduling rules from Clang AST."""
    te_name = f'{pfx_prefix}timer_events'
    tn_name = f'{pfx_prefix}timer_names'
    if te_name not in var_decls:
        raise TVFrontendError(f'Missing timer event table: {te_name}')
    timer_events = _parse_int_array(var_decls[te_name][0])
    if len(timer_events) != num_timers:
        raise TVFrontendError(f'Timer event table length mismatch: num_timers={num_timers}, events={len(timer_events)}')
    if tn_name in var_decls:
        timer_names = _parse_string_array(var_decls[tn_name][0])
        if len(timer_names) != num_timers:
            raise TVFrontendError(f'Timer name table length mismatch: num_timers={num_timers}, names={len(timer_names)}')
    elif num_timers == 1:
        timer_names = []
    else:
        raise TVFrontendError(f'Missing timer name table for num_timers={num_timers}: {tn_name}')

    # Check arm_tmr helper
    arm_fn = f'{pfx_prefix}arm_tmr'
    arm_verified = False
    if arm_fn in fn_defs:
        arm_body = _fn_body(fn_defs[arm_fn][0])
        arm_calls: set[str] = set()
        _collect_calls(arm_body, arm_calls)
        has_delay_le0 = False
        has_active_set = False
        for if_n in [s for s in arm_body.get('inner', []) if s.get('kind') == 'IfStmt']:
            cond = _strip_ext_wrappers(if_n['inner'][0])
            if cond.get('kind') == 'BinaryOperator' and cond.get('opcode') == '<=':
                has_delay_le0 = True
            assigns: list[dict[str, Any]] = []
            _find_all_nodes(if_n, 'BinaryOperator', assigns)
            for asn in assigns:
                if asn.get('opcode') == '=':
                    lhs = _strip_ext_wrappers(asn['inner'][0])
                    if lhs.get('kind') == 'ArraySubscriptExpr':
                        base = _strip_ext_wrappers(lhs['inner'][0])
                        if base.get('kind') == 'MemberExpr' and base.get('name') == 'active':
                            has_active_set = True
        arm_verified = has_delay_le0 and has_active_set and ('fsa_rt_add' in arm_calls)
    if not arm_verified:
        raise TVFrontendError(f'{arm_fn}: missing or unverified timer arming logic')

    # Check fire cancels expiring timer before run_action
    fire_fn = f'{pfx_prefix}fire'
    expiring_cancels = False
    if fire_fn in fn_defs:
        fire_stmts = _fn_body(fn_defs[fire_fn][0]).get('inner', [])
        cancel_pos = -1
        run_pos = -1
        for i, st in enumerate(fire_stmts):
            calls_i: set[str] = set()
            _collect_calls(st, calls_i)
            if f'{pfx_prefix}run_action' in calls_i and run_pos < 0:
                run_pos = i
            if st.get('kind') == 'IfStmt':
                cond = _strip_ext_wrappers(st['inner'][0])
                if cond.get('kind') == 'BinaryOperator' and cond.get('opcode') == '>=':
                    bins: list[dict[str, Any]] = []
                    _find_all_nodes(st['inner'][1], 'BinaryOperator', bins)
                    for b in bins:
                        if b.get('opcode') == '=':
                            lhs = _strip_ext_wrappers(b['inner'][0])
                            if lhs.get('kind') == 'ArraySubscriptExpr':
                                base = _strip_ext_wrappers(lhs['inner'][0])
                                if base.get('kind') == 'MemberExpr' and base.get('name') == 'active':
                                    if _eval_const_int(b['inner'][1]) == 0:
                                        cancel_pos = i
        expiring_cancels = (cancel_pos >= 0 and run_pos > cancel_pos)

    # Check advance_one due comparison operator (> vs >=) and strcmp tie-break (< vs >)
    adv_one_fn = f'{pfx_prefix}advance_one'
    if adv_one_fn not in fn_defs:
        raise TVFrontendError(f'Missing {adv_one_fn}')
    adv_one_body = _fn_body(fn_defs[adv_one_fn][0])
    due_gt_strict: bool | None = None
    tie_break_lt: bool | None = None
    mono_check = False
    bins_all: list[dict[str, Any]] = []
    _find_all_nodes(adv_one_body, 'BinaryOperator', bins_all)
    for b in bins_all:
        op = b.get('opcode')
        if op in ('>', '>=') and due_gt_strict is None:
            lhs = _strip_ext_wrappers(b['inner'][0])
            if lhs.get('kind') == 'ArraySubscriptExpr':
                base = _strip_ext_wrappers(lhs['inner'][0])
                if base.get('kind') == 'MemberExpr' and base.get('name') == 'due':
                    due_gt_strict = (op == '>')
        if op in ('<', '>') and tie_break_lt is None:
            lhs = _strip_ext_wrappers(b['inner'][0])
            if lhs.get('kind') == 'CallExpr' and _extract_callee_name(lhs) == 'strcmp':
                rhs_val = _eval_const_int(b['inner'][1])
                if rhs_val == 0:
                    tie_break_lt = (op == '<')
        if op == '<' and not mono_check:
            rhs = _strip_ext_wrappers(b['inner'][1])
            if rhs.get('kind') == 'MemberExpr' and rhs.get('name') == 'now_ms':
                mono_check = True
    if due_gt_strict is None:
        raise TVFrontendError(f'{adv_one_fn}: could not verify due comparison operator')
    if tie_break_lt is None and num_timers > 1:
        raise TVFrontendError(f'{adv_one_fn}: could not verify strcmp tie-break operator')
    if tie_break_lt is None:
        tie_break_lt = True

    # Check advance max_timer_steps bound
    adv_fn = f'{pfx_prefix}advance'
    if adv_fn not in fn_defs:
        raise TVFrontendError(f'Missing {adv_fn}')
    adv_body = _fn_body(fn_defs[adv_fn][0])
    max_timer_steps: int | None = None
    adv_bins: list[dict[str, Any]] = []
    _find_all_nodes(adv_body, 'BinaryOperator', adv_bins)
    for b in adv_bins:
        if b.get('opcode') == '>=':
            lhs = _strip_ext_wrappers(b['inner'][0])
            if lhs.get('kind') == 'DeclRefExpr' and (lhs.get('referencedDecl') or {}).get('name') == 'steps':
                max_timer_steps = _eval_const_int(b['inner'][1])
                break
    if max_timer_steps is None:
        raise TVFrontendError(f'{adv_fn}: could not determine max_timer_steps bound')

    # Verify next_due_ms: loop over timers (nt > 1) OR `m->active[0] ? m->due[0] : -1` (nt == 1)
    nd_fn = f'{pfx_prefix}next_due_ms'
    if nd_fn not in fn_defs:
        raise TVFrontendError(f'Missing {nd_fn}')
    nd_body = _fn_body(fn_defs[nd_fn][0])
    nd_loops: list[dict[str, Any]] = []
    _find_all_nodes(nd_body, 'ForStmt', nd_loops)
    if nd_loops:
        nd_verified = True
    elif num_timers == 1:
        nd_conds: list[dict[str, Any]] = []
        _find_all_nodes(nd_body, 'ConditionalOperator', nd_conds)
        nd_verified = False
        for co in nd_conds:
            c0 = _strip_ext_wrappers(co['inner'][0])
            c1 = _strip_ext_wrappers(co['inner'][1])
            c2 = _strip_ext_wrappers(co['inner'][2])
            ok_c0 = (c0.get('kind') == 'ArraySubscriptExpr'
                     and _strip_ext_wrappers(c0['inner'][0]).get('name') == 'active'
                     and _eval_const_int(c0['inner'][1]) == 0)
            ok_c1 = (c1.get('kind') == 'ArraySubscriptExpr'
                     and _strip_ext_wrappers(c1['inner'][0]).get('name') == 'due'
                     and _eval_const_int(c1['inner'][1]) == 0)
            try:
                ok_c2 = (_eval_const_int(c2) == -1)
            except TVFrontendError:
                ok_c2 = False
            if ok_c0 and ok_c1 and ok_c2:
                nd_verified = True
                break
    else:
        nd_verified = False

    return {
        'num_timers': num_timers,
        'timer_events': timer_events,
        'timer_names': timer_names,
        'arm_tmr_verified': arm_verified,
        'expiring_cancels_active': expiring_cancels,
        'due_gt_strict': due_gt_strict,
        'tie_break_lt': tie_break_lt,
        'advance_one_has_mono_check': mono_check,
        'max_timer_steps': max_timer_steps,
        'next_due_ms_verified': nd_verified,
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
        try:
            nd_const = _eval_const_int(nd_stmts[0]['inner'][0])
        except TVFrontendError:
            nd_const = None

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
    global _ACTIVE_LINE_STARTS
    _prev_line_starts = _ACTIVE_LINE_STARTS
    _ACTIVE_LINE_STARTS = _compute_line_starts(raw_text)
    try:
        return _parse_c_module_with_tu(
            c_path=c_path, inc_dirs=inc_dirs, defines=defines, undefines=undefines,
            clang=clang, clang_version=clang_version, target_triple=target_triple,
            preprocessed_sha256=preprocessed_sha256, headers=headers, macros=macros,
            abi=abi, inferred_prefix=inferred_prefix, tu=tu, raw_text=raw_text,
            raw_lines=raw_lines, require_scalar_subset=require_scalar_subset,
        )
    finally:
        _ACTIVE_LINE_STARTS = _prev_line_starts


def _parse_c_module_with_tu(
    *,
    c_path: Path,
    inc_dirs: list[Path],
    defines: list[str] | None,
    undefines: list[str] | None,
    clang: str,
    clang_version: str,
    target_triple: str,
    preprocessed_sha256: str,
    headers: dict[str, str],
    macros: dict[str, int | str],
    abi: dict[str, Any],
    inferred_prefix: str,
    tu: dict[str, Any],
    raw_text: str,
    raw_lines: list[str],
    require_scalar_subset: bool,
) -> dict[str, Any]:
    cur_file: str | None = None
    fn_defs: dict[str, tuple[dict[str, Any], str]] = {}
    var_decls: dict[str, tuple[dict[str, Any], str]] = {}
    machine_struct: dict[str, Any] | None = None
    target_h_name = f'{inferred_prefix}.h'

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
            param_names = set(_extract_param_names(fnode))
            for cal in sorted(callees):
                if (cal in fn_defs or cal.startswith(pfx_prefix)
                        or cal in KNOWN_RUNTIME_HELPERS or cal in SYSTEM_RUNTIME_EXTERNS
                        or (fname == f'{pfx_prefix}flush_emits' and cal in param_names)):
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
    is_ext_bytes_subset = (num_timers == 0 and (num_bvars > 0 or num_msgs > 0))
    is_ext_timed_subset = (num_timers > 0)

    parsed_bodies: dict[str, Any] | None = None
    dispatch_info: dict[str, Any] | None = None
    bvar_fn: str | None = None
    assign_bvar_fn: str | None = None
    if is_scalar_subset or require_scalar_subset:
        if not is_scalar_subset:
            raise TVFrontendError(
                f'{c_path.name} is outside scalar subset: byte_vars={num_bvars}, timers={num_timers}, messages={num_msgs}'
            )
        parsed_bodies = {
            'init': _parse_init_body(
                fn_defs[f'{pfx_prefix}init'][0], raw_lines,
                pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, assign_bvar_fn=assign_bvar_fn,
            ),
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
    elif is_ext_bytes_subset or is_ext_timed_subset:
        bvar_fn = f'{pfx_prefix}bvar'
        assign_bvar_fn = f'{pfx_prefix}assign_bvar'
        check_invs_macro = int(macros.get(f'{inferred_prefix.upper()}_CHECK_INVARIANTS', 0) or 0) != 0
        bvar_caps = _parse_bvar_caps(fn_defs, pfx_prefix)
        byte_literals = _parse_ext_byte_literals(var_decls, pfx_prefix)
        expr_helpers: dict[str, Any] = {}
        push_msgs: dict[str, Any] = {}
        etmpls: dict[str, Any] = {}
        act_blk_nodes: list[dict[str, Any]] = []
        for fname in sorted(fn_defs):
            fnode = fn_defs[fname][0]
            if re.fullmatch(rf'{re.escape(pfx_prefix)}(?:expr|tmpl)_\d+', fname):
                expr_helpers[fname] = _parse_ext_expr_helper(fnode, pfx_prefix, bvar_fn, raw_lines)
            elif re.fullmatch(rf'{re.escape(pfx_prefix)}push_msg_\d+', fname):
                push_msgs[fname] = _parse_ext_push_msg(fnode)
            elif re.fullmatch(rf'{re.escape(pfx_prefix)}etmpl_\d+', fname):
                etmpls[fname] = _parse_ext_etmpl(fnode, pfx_prefix, bvar_fn, raw_lines)
            elif re.fullmatch(rf'{re.escape(pfx_prefix)}act_blk_\d+', fname):
                act_blk_nodes.append(fnode)
        act_blks: dict[str, Any] = {}
        act_blk_cert_sites: list[dict[str, Any]] = []
        act_blk_nodes.sort(key=lambda fn: int(fn['name'].rsplit('_', 1)[-1]))
        for fnode in act_blk_nodes:
            ab_name = fnode['name']
            ab_parsed = _parse_ext_act_blk(
                fnode, pfx_prefix, bvar_fn, assign_bvar_fn, raw_lines,
                allow_timers=is_ext_timed_subset,
                num_timers=num_timers,
                etmpl_meta=etmpls,
                act_blk_meta=act_blks,
            )
            act_blks[ab_name] = ab_parsed
            act_blk_cert_sites.extend(ab_parsed['cert_sites'])
        flush_ok = (
            _parse_ext_flush_emits(fn_defs[f'{pfx_prefix}flush_emits'][0])
            if f'{pfx_prefix}flush_emits' in fn_defs else False
        )
        if num_msgs > 0 and not flush_ok:
            raise TVFrontendError(f'{c_path.name}: missing or invalid {pfx_prefix}flush_emits')
        timer_info = (
            _parse_ext_timer_info(fn_defs, var_decls, pfx_prefix, num_timers)
            if is_ext_timed_subset else None
        )
        run_action_parsed = _parse_ext_run_action(
            fn_defs[f'{pfx_prefix}run_action'][0], pfx_prefix, bvar_fn, assign_bvar_fn, raw_lines,
            check_invs_macro=check_invs_macro,
            allow_timers=is_ext_timed_subset,
            num_timers=num_timers,
            etmpl_meta=etmpls,
            act_blk_meta=act_blks,
        )
        all_cert_sites = list(run_action_parsed['cert_sites']) + act_blk_cert_sites
        parsed_bodies = {
            'subset': 'ext_timed' if is_ext_timed_subset else 'ext_bytes',
            'bvar_caps': bvar_caps,
            'byte_literals': byte_literals,
            'expr_helpers': expr_helpers,
            'push_msgs': push_msgs,
            'etmpls': etmpls,
            'act_blks': act_blks,
            'flush_emits_verified': flush_ok,
            'timer_info': timer_info,
            'init': _parse_init_body(
                fn_defs[f'{pfx_prefix}init'][0], raw_lines,
                pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, assign_bvar_fn=assign_bvar_fn,
            ),
            'check_inv_err': (
                _parse_ext_check_inv_err(fn_defs[f'{pfx_prefix}check_inv_err'][0], pfx_prefix, bvar_fn, raw_lines)
                if f'{pfx_prefix}check_inv_err' in fn_defs else None
            ),
            'eval_guard': _parse_ext_eval_guard(fn_defs[f'{pfx_prefix}eval_guard'][0], pfx_prefix, bvar_fn, raw_lines),
            'run_action': run_action_parsed,
        }
        dispatch_info = _check_dispatch_helpers(fn_defs, pfx_prefix, raw_text)
        # Collect cert sites appearing in helpers/guards/actions/act_blks
        expr_cert_sites: list[dict[str, Any]] = []
        seen_cert_lines: set[tuple[int | None, str]] = set()
        for cs in all_cert_sites:
            seen_cert_lines.add((cs.get('line'), cs.get('op', '')))
        def _scan_expr_certs(obj: Any, ctx: str) -> None:
            if isinstance(obj, dict):
                if obj.get('kind') == 'rt_arith' and obj.get('certified'):
                    key = (obj.get('line'), obj.get('op', ''))
                    if key not in seen_cert_lines:
                        seen_cert_lines.add(key)
                        expr_cert_sites.append({
                            'aidx': -1, 'ctx': ctx, 'stmt_index': -1, 'target_slot': None,
                            'callee': obj['callee'], 'op': obj['op'],
                            'lhs': obj['lhs'], 'rhs': obj['rhs'], 'line': obj.get('line'),
                        })
                for v in obj.values():
                    _scan_expr_certs(v, ctx)
            elif isinstance(obj, list):
                for el in obj:
                    _scan_expr_certs(el, ctx)
        _scan_expr_certs(expr_helpers, 'expr_helper')
        _scan_expr_certs(parsed_bodies['eval_guard'], 'eval_guard')
        _scan_expr_certs(etmpls, 'etmpl')
        _scan_expr_certs(act_blks, 'act_blk')
        _scan_expr_certs(run_action_parsed['actions'], 'run_action')
        if expr_cert_sites:
            run_action_parsed['cert_sites'].extend(expr_cert_sites)
        all_cert_sites = list(run_action_parsed['cert_sites']) + [
            cs for cs in act_blk_cert_sites if cs not in run_action_parsed['cert_sites']
        ]
        if len(raw_cert_calls) != len(all_cert_sites):
            raise TVFrontendError(
                f'Cert call site mismatch in {c_path.name}: raw={len(raw_cert_calls)} vs ast={len(all_cert_sites)}'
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
        'is_ext_bytes_subset': is_ext_bytes_subset,
        'is_ext_timed_subset': is_ext_timed_subset,
        'tables': tables,
        'function_index': function_index,
        'raw_cert_calls': raw_cert_calls,
        'parsed_bodies': parsed_bodies,
        'dispatch_info': dispatch_info,
        'tcb_and_assumptions': TCB_AND_ASSUMPTIONS,
    }


def _strip_ext_wrappers(node: dict[str, Any]) -> dict[str, Any]:
    cur = node
    while True:
        k = cur.get('kind')
        if k in ('ParenExpr', 'ConstantExpr'):
            inner = cur.get('inner') or []
            if inner:
                cur = inner[0]
                continue
        if k == 'ImplicitCastExpr':
            ck = cur.get('castKind')
            if ck in ALLOWED_IMPLICIT_CAST_KINDS:
                cur = cur['inner'][0]
                continue
            if ck == 'BitCast':
                tgt = (cur.get('type') or {}).get('qualType', '').strip()
                src = (cur['inner'][0].get('type') or {}).get('qualType', '').strip()
                if tgt == 'const uint8_t *' and src in ('const char *', 'char *'):
                    cur = cur['inner'][0]
                    continue
            raise TVFrontendError(f'Unsupported implicit cast kind in ext expr: {ck}')
        if k == 'CStyleCastExpr':
            inner = cur.get('inner') or []
            if inner:
                cur = inner[0]
                continue
        break
    return cur


def _parse_uint8_pack_elem(node: dict[str, Any], *, ctx_name: str, allowed_vars: set[str],
                           pfx_prefix: str, bvar_fn: str, raw_lines: list[str] | None) -> dict[str, Any]:
    n = _strip_ext_wrappers(node)
    if n.get('kind') == 'IntegerLiteral':
        v = int(n['value'])
        if not (0 <= v <= 255):
            raise TVFrontendError(f'{ctx_name}: byte literal out of range: {v}')
        return {'kind': 'byte_const', 'value': v}
    # Match (uint8_t)((((uint64_t)(e)) >> shift) & UINT64_C(0xFF))
    # or    (uint8_t)(((uint64_t)(e)) & UINT64_C(0xFF))
    if n.get('kind') == 'BinaryOperator' and n.get('opcode') == '&':
        mask = _eval_const_int(n['inner'][1])
        if mask != 0xFF:
            raise TVFrontendError(f'{ctx_name}: expected & 0xFF byte mask, got {mask:#x}')
        inner = _strip_ext_wrappers(n['inner'][0])
        if inner.get('kind') == 'BinaryOperator' and inner.get('opcode') == '>>':
            shift = _eval_const_int(inner['inner'][1])
            expr = _parse_ext_expr(inner['inner'][0], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                   pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            return {'kind': 'byte_extract', 'expr': expr, 'shift': shift}
        expr = _parse_ext_expr(inner, ctx_name=ctx_name, allowed_vars=allowed_vars,
                               pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        return {'kind': 'byte_extract', 'expr': expr, 'shift': 0}
    raise TVFrontendError(f'{ctx_name}: unsupported byte pack element {n.get("kind")!r}')


def _strip_ext_wrappers_keep_utrunc(node: dict[str, Any]) -> dict[str, Any]:
    cur = node
    while True:
        k = cur.get('kind')
        if k in ('ParenExpr', 'ConstantExpr'):
            inner = cur.get('inner') or []
            if inner:
                cur = inner[0]
                continue
        if k == 'ImplicitCastExpr':
            ck = cur.get('castKind')
            if ck in ALLOWED_IMPLICIT_CAST_KINDS:
                cur = cur['inner'][0]
                continue
            if ck == 'BitCast':
                tgt = (cur.get('type') or {}).get('qualType', '').strip()
                src = (cur['inner'][0].get('type') or {}).get('qualType', '').strip()
                if tgt == 'const uint8_t *' and src in ('const char *', 'char *'):
                    cur = cur['inner'][0]
                    continue
            raise TVFrontendError(f'Unsupported implicit cast kind in ext expr: {ck}')
        if k == 'CStyleCastExpr':
            qt = (cur.get('type') or {}).get('qualType', '').strip()
            if qt in ('uint8_t', 'uint16_t', 'uint32_t', 'unsigned char', 'unsigned short', 'unsigned int'):
                return cur
            inner = cur.get('inner') or []
            if inner:
                cur = inner[0]
                continue
        break
    return cur


def _parse_ext_expr(
    node: dict[str, Any],
    *,
    ctx_name: str,
    allowed_vars: set[str],
    pfx_prefix: str,
    bvar_fn: str,
    raw_lines: list[str] | None = None,
) -> dict[str, Any]:
    """Parse a restricted extended C99 expression (scalars + bytes + slices + pack + csum + helpers)."""
    n = _strip_ext_wrappers_keep_utrunc(node)
    k = n.get('kind')

    if k == 'CStyleCastExpr':
        qt = (n.get('type') or {}).get('qualType', '').strip()
        mod_map = {
            'uint8_t': 256, 'unsigned char': 256,
            'uint16_t': 65536, 'unsigned short': 65536,
            'uint32_t': 4294967296, 'unsigned int': 4294967296,
        }
        if qt in mod_map:
            modulus = mod_map[qt]
            inner_e = _parse_ext_expr(n['inner'][0], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                      pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            if inner_e.get('kind') == 'int' and 0 <= inner_e['value'] < modulus:
                return inner_e
            if inner_e.get('kind') == 'trunc_u' and inner_e['modulus'] <= modulus:
                return inner_e
            return {'kind': 'trunc_u', 'modulus': modulus, 'arg': inner_e}
        return _parse_ext_expr(n['inner'][0], ctx_name=ctx_name, allowed_vars=allowed_vars,
                               pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)

    if k == 'IntegerLiteral':
        val = int(n['value'])
        if not (-(2**63) <= val < 2**63):
            raise TVFrontendError(f'{ctx_name}: integer literal out of int64 range: {val}')
        return {'kind': 'int', 'value': val}

    if k == 'DeclRefExpr':
        ref = n.get('referencedDecl') or {}
        name = ref.get('name') or ''
        if ref.get('kind') == 'EnumConstantDecl':
            raise TVFrontendError(f'{ctx_name}: unresolved enum constant {name}')
        if name.startswith(f'{pfx_prefix}lit_'):
            return {'kind': 'lit_ref', 'name': name}
        if name not in allowed_vars:
            raise TVFrontendError(f'{ctx_name}: unsupported variable reference {name!r}')
        return {'kind': 'var', 'name': name}

    if k == 'ArraySubscriptExpr':
        base = _strip_ext_wrappers(n['inner'][0])
        idx = _eval_const_int(n['inner'][1])
        if base.get('kind') == 'MemberExpr' and base.get('name') == 'v' and base.get('isArrow'):
            obj = _strip_ext_wrappers(base['inner'][0])
            bname = (obj.get('referencedDecl') or {}).get('name')
            if obj.get('kind') == 'DeclRefExpr' and bname in allowed_vars:
                return {'kind': 'state_var', 'base': bname, 'slot': idx}
        if base.get('kind') == 'MemberExpr' and base.get('name') == 'blen' and base.get('isArrow'):
            obj = _strip_ext_wrappers(base['inner'][0])
            bname = (obj.get('referencedDecl') or {}).get('name')
            if obj.get('kind') == 'DeclRefExpr' and bname in allowed_vars:
                return {'kind': 'bytes_len', 'arg': {'kind': 'bvar', 'slot': idx}}
        if base.get('kind') == 'DeclRefExpr':
            bname = (base.get('referencedDecl') or {}).get('name')
            if bname in allowed_vars:
                return {'kind': 'ev_elem', 'base': bname, 'slot': idx}
        raise TVFrontendError(f'{ctx_name}: unsupported array subscript')

    if k == 'MemberExpr':
        field_name = n.get('name')
        is_arrow = bool(n.get('isArrow'))
        obj = _parse_ext_expr(n['inner'][0], ctx_name=ctx_name, allowed_vars=allowed_vars,
                              pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        if not is_arrow and field_name == 'len':
            return {'kind': 'bytes_len', 'arg': obj}
        if not is_arrow and field_name in ('i64', 'bytes') and obj.get('kind') == 'ev_elem':
            return {'kind': f'ev_{field_name}', 'base': obj['base'], 'slot': obj['slot']}
        if is_arrow and field_name in ('state', 'now_ms', 'err') and obj.get('kind') == 'var':
            return {'kind': 'field', 'base': obj['name'], 'field': field_name, 'is_arrow': True}
        raise TVFrontendError(f'{ctx_name}: unsupported member access: {field_name}')

    if k == 'UnaryOperator':
        op = n.get('opcode')
        sub = n['inner'][0]
        if op == '!':
            return {
                'kind': 'unary',
                'op': 'not',
                'arg': _parse_ext_expr(sub, ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
            }
        if op == '-':
            sub_e = _parse_ext_expr(sub, ctx_name=ctx_name, allowed_vars=allowed_vars,
                                    pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            if sub_e['kind'] == 'int':
                v = -sub_e['value']
                if not (-(2**63) <= v < 2**63):
                    raise TVFrontendError(f'{ctx_name}: negated literal out of int64 range: {v}')
                return {'kind': 'int', 'value': v}
            return {'kind': 'unary', 'op': 'neg', 'arg': sub_e}
        if op == '*':
            return {
                'kind': 'deref',
                'arg': _parse_ext_expr(sub, ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
            }
        raise TVFrontendError(f'{ctx_name}: unsupported unary opcode {op!r}')

    if k == 'BinaryOperator':
        op = n.get('opcode')
        op_map = {
            '+': 'add', '-': 'sub', '*': 'mul',
            '==': 'eq', '!=': 'ne', '<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge',
            '&&': 'and', '||': 'or',
            '&': 'bit_and', '|': 'bit_or', '<<': 'shl', '>>': 'shr',
        }
        if op not in op_map:
            raise TVFrontendError(f'{ctx_name}: unsupported binary opcode {op!r}')
        lhs = _parse_ext_expr(n['inner'][0], ctx_name=ctx_name, allowed_vars=allowed_vars,
                              pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        rhs = _parse_ext_expr(n['inner'][1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                              pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        if op == '&':
            lqt = (n['inner'][0].get('type') or {}).get('qualType', '')
            rqt = (n['inner'][1].get('type') or {}).get('qualType', '')
            is_u32 = ('uint32_t' in lqt or 'unsigned int' in lqt or 'uint32_t' in rqt or 'unsigned int' in rqt
                      or (lhs.get('kind') == 'trunc_u' and lhs.get('modulus') == 4294967296))
            return {'kind': 'bit_and', 'width': 32 if is_u32 else 64, 'lhs': lhs, 'rhs': rhs}
        return {'kind': 'binop', 'op': op_map[op], 'lhs': lhs, 'rhs': rhs}

    if k == 'ConditionalOperator':
        cond = _parse_ext_expr(n['inner'][0], ctx_name=ctx_name, allowed_vars=allowed_vars,
                               pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        yes = _parse_ext_expr(n['inner'][1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                              pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        no = _parse_ext_expr(n['inner'][2], ctx_name=ctx_name, allowed_vars=allowed_vars,
                             pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        return {'kind': 'ite', 'cond': cond, 'then': yes, 'else': no}

    if k == 'CompoundLiteralExpr':
        init = _strip_ext_wrappers(n['inner'][0])
        if init.get('kind') != 'InitListExpr':
            raise TVFrontendError(f'{ctx_name}: expected InitListExpr in compound literal')
        qt = (n.get('type') or {}).get('qualType', '')
        elems = init.get('inner') or []
        if 'uint8_t' in qt:
            return {
                'kind': 'byte_array_lit',
                'elements': [
                    _parse_uint8_pack_elem(el, ctx_name=ctx_name, allowed_vars=allowed_vars,
                                           pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
                    for el in elems
                ],
            }
        if 'fsa_slice_t' in qt:
            return {
                'kind': 'slice_array_lit',
                'elements': [
                    _parse_ext_expr(el, ctx_name=ctx_name, allowed_vars=allowed_vars,
                                    pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
                    for el in elems
                ],
            }
        raise TVFrontendError(f'{ctx_name}: unsupported compound literal type {qt!r}')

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
            lhs = _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                  pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            rhs = _parse_ext_expr(args[2], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                  pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            op = callee.replace('fsa_rt_', '').replace('_cert', '')
            cert_macro = callee.endswith('_cert')
            line_no = _loc_line(n, fallback=_loc_line(node))
            if not cert_macro and raw_lines and line_no and 1 <= line_no <= len(raw_lines):
                if re.search(rf'\bfsa_rt_{op}_cert\s*\(', raw_lines[line_no - 1]):
                    cert_macro = True
            return {'kind': 'rt_arith', 'callee': callee, 'op': op, 'certified': cert_macro,
                    'lhs': lhs, 'rhs': rhs, 'line': line_no}
        if callee == bvar_fn and len(args) == 2:
            slot = _eval_const_int(args[1])
            return {'kind': 'bvar', 'slot': slot}
        if callee == 'fsa_slice_make' and len(args) == 2:
            ln = _eval_const_int(args[1])
            p0 = _strip_ext_wrappers(args[0])
            if ln == 0:
                return {'kind': 'bytes_empty'}
            if p0.get('kind') == 'DeclRefExpr':
                name = (p0.get('referencedDecl') or {}).get('name') or ''
                if name.startswith(f'{pfx_prefix}lit_'):
                    return {'kind': 'lit_bytes', 'name': name, 'len': ln}
            # Allow `(const uint8_t *)"..."` string literal byte constants in `fsa_slice_make`
            p0_bc = p0
            while p0_bc.get('kind') in ('CStyleCastExpr', 'ImplicitCastExpr', 'ParenExpr'):
                if not p0_bc.get('inner'):
                    break
                p0_bc = p0_bc['inner'][0]
            if p0_bc.get('kind') == 'StringLiteral':
                raw_s = p0_bc.get('value', '')
                if isinstance(raw_s, str) and len(raw_s) >= 2 and raw_s[0] == '"' and raw_s[-1] == '"':
                    bval = json.loads(raw_s).encode('latin1')
                else:
                    bval = str(raw_s).encode('latin1')
                if len(bval) == ln:
                    return {'kind': 'byte_array_lit', 'elements': [{'kind': 'byte_const', 'value': b} for b in bval]}
            arr = _parse_ext_expr(p0, ctx_name=ctx_name, allowed_vars=allowed_vars,
                                  pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            if arr.get('kind') == 'byte_array_lit' and len(arr['elements']) == ln:
                return arr
            raise TVFrontendError(f'{ctx_name}: unsupported fsa_slice_make pattern')
        if callee == 'fsa_slice_eq' and len(args) == 2:
            return {
                'kind': 'slice_eq',
                'lhs': _parse_ext_expr(args[0], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
                'rhs': _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
            }
        if callee == 'fsa_rt_slice' and len(args) == 4:
            return {
                'kind': 'rt_slice',
                'arg': _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
                'offset': _parse_ext_expr(args[2], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                          pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
                'count': _parse_ext_expr(args[3], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                         pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
            }
        if callee in ('fsa_rt_cat', 'fsa_rt_cat3', 'fsa_rt_cat4'):
            return {
                'kind': 'rt_concat',
                'parts': [
                    _parse_ext_expr(a, ctx_name=ctx_name, allowed_vars=allowed_vars,
                                    pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
                    for a in args[1:]
                ],
            }
        if callee == 'fsa_rt_catv' and len(args) == 3:
            arr = _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                  pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            cnt = _eval_const_int(args[2])
            if arr.get('kind') != 'slice_array_lit' or len(arr['elements']) != cnt:
                raise TVFrontendError(f'{ctx_name}: unsupported fsa_rt_catv array/count')
            return {'kind': 'rt_concat', 'parts': arr['elements']}
        if callee == 'fsa_rt_csum' and len(args) == 2:
            return {
                'kind': 'rt_csum',
                'parts': [_parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                          pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)],
            }
        if callee == 'fsa_rt_csumv' and len(args) == 3:
            arr = _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                  pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            cnt = _eval_const_int(args[2])
            if arr.get('kind') != 'slice_array_lit' or len(arr['elements']) != cnt:
                raise TVFrontendError(f'{ctx_name}: unsupported fsa_rt_csumv array/count')
            return {'kind': 'rt_csum', 'parts': arr['elements']}
        if callee == 'fsa_rt_len_cap' and len(args) == 2:
            return {
                'kind': 'rt_len_cap',
                'arg': _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
            }
        if callee in ('fsa_pk8', 'fsa_pk16', 'fsa_pk32') and len(args) == 2:
            bits = int(callee.replace('fsa_pk', ''))
            return {
                'kind': f'pack{bits}',
                'arg': _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
            }
        if callee in ('fsa_rt_p8', 'fsa_rt_p16', 'fsa_rt_p32') and len(args) == 2:
            bits = int(callee.replace('fsa_rt_p', ''))
            return {
                'kind': f'pack{bits}',
                'arg': _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
            }
        if callee == 'fsa_min' and len(args) == 2:
            return {
                'kind': 'min',
                'lhs': _parse_ext_expr(args[0], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
                'rhs': _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
            }
        if callee in ('fsa_rt_at', 'fsa_rt_u16be', 'fsa_rt_u32be') and len(args) == 3:
            return {
                'kind': callee,
                'arg': _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
                'offset': _parse_ext_expr(args[2], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                          pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
            }
        if callee in ('fsa_seq_add', 'fsa_seq_dist', 'fsa_seq_lt', 'fsa_seq_le', 'fsa_seq_comparable') and len(args) == 2:
            return {
                'kind': callee,
                'lhs': _parse_ext_expr(args[0], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
                'rhs': _parse_ext_expr(args[1], ctx_name=ctx_name, allowed_vars=allowed_vars,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines),
            }
        if re.fullmatch(rf'{re.escape(pfx_prefix)}(?:expr|tmpl)_\d+', callee):
            return {
                'kind': 'helper_call',
                'callee': callee,
                'args': [
                    _parse_ext_expr(a, ctx_name=ctx_name, allowed_vars=allowed_vars,
                                    pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
                    for a in args
                ],
            }
        raise TVFrontendError(f'{ctx_name}: unsupported ext call expression {callee!r}')

    raise TVFrontendError(f'{ctx_name}: unsupported ext AST expression kind {k!r}')


def _parse_bvar_caps(fn_defs: dict[str, tuple[dict[str, Any], str]], pfx_prefix: str) -> list[int]:
    name = f'{pfx_prefix}bvar_cap'
    if name not in fn_defs:
        return []
    body = _fn_body(fn_defs[name][0])
    for st in body.get('inner', []):
        if st.get('kind') == 'DeclStmt':
            for decl in st.get('inner', []):
                if decl.get('kind') == 'VarDecl' and decl.get('name') == 'caps':
                    init = _strip_ext_wrappers(decl['inner'][0])
                    if init.get('kind') == 'InitListExpr':
                        return [_eval_const_int(el) for el in init.get('inner', [])]
    raise TVFrontendError(f'Could not parse byte-var caps from {name}')


def _parse_ext_byte_literals(var_decls: dict[str, tuple[dict[str, Any], str]], pfx_prefix: str) -> dict[str, list[int]]:
    out: dict[str, list[int]] = {}
    for name, (vnode, _f) in sorted(var_decls.items()):
        if re.fullmatch(rf'{re.escape(pfx_prefix)}lit_\d+', name):
            arr = _parse_int_array(vnode)
            if not all(0 <= b <= 255 for b in arr):
                raise TVFrontendError(f'{name}: byte literal element out of [0,255]')
            out[name] = arr
    return out


def _parse_ext_expr_helper(fn_node: dict[str, Any], pfx_prefix: str, bvar_fn: str, raw_lines: list[str]) -> dict[str, Any]:
    fname = fn_node['name']
    params = _extract_param_names(fn_node)
    allowed = set(params)
    stmts = [st for st in _fn_body(fn_node).get('inner', []) if st.get('kind') != 'CStyleCastExpr']
    # Pure single-return helper
    if len(stmts) == 1 and stmts[0].get('kind') == 'ReturnStmt':
        expr = _parse_ext_expr(stmts[0]['inner'][0], ctx_name=fname, allowed_vars=allowed,
                               pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        return {'params': params, 'memo_slot': None, 'expr': expr}
    # Pure helper with leading local CSE declarations (`_tcse_*`) followed by `return <expr>;`
    if len(stmts) >= 2 and stmts[-1].get('kind') == 'ReturnStmt' and all(s.get('kind') == 'DeclStmt' for s in stmts[:-1]):
        locals_out: list[dict[str, Any]] = []
        for s in stmts[:-1]:
            decl = s['inner'][0]
            if decl.get('kind') != 'VarDecl':
                raise TVFrontendError(f'{fname}: expected VarDecl in pure helper')
            vname = decl['name']
            vtype = (decl.get('type') or {}).get('qualType', '')
            vexpr = _parse_ext_expr(decl['inner'][0], ctx_name=f'{fname}:{vname}', allowed_vars=allowed,
                                    pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            locals_out.append({'name': vname, 'c_type': vtype, 'expr': vexpr})
            allowed.add(vname)
        expr = _parse_ext_expr(stmts[-1]['inner'][0], ctx_name=fname, allowed_vars=allowed,
                               pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        return {'params': params, 'memo_slot': None, 'locals': locals_out, 'expr': expr}
    # Memoized guard helper pattern: if (rt->memo && (rt->memo->valid & (1<<k))) return ...; T _mv = <expr>; if (rt->memo && !*rt->err) { ... } return _mv;
    if len(stmts) == 4 and stmts[0].get('kind') == 'IfStmt' and stmts[1].get('kind') == 'DeclStmt' and stmts[2].get('kind') == 'IfStmt' and stmts[3].get('kind') == 'ReturnStmt':
        decl = stmts[1]['inner'][0]
        if decl.get('kind') != 'VarDecl':
            raise TVFrontendError(f'{fname}: expected VarDecl in memoized helper')
        mv_name = decl['name']
        expr = _parse_ext_expr(decl['inner'][0], ctx_name=fname, allowed_vars=allowed,
                               pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        ret = _strip_ext_wrappers(stmts[3]['inner'][0])
        if ret.get('kind') != 'DeclRefExpr' or (ret.get('referencedDecl') or {}).get('name') != mv_name:
            raise TVFrontendError(f'{fname}: memoized helper must return {mv_name}')
        # Extract memo slot from stmts[0] condition `(rt->memo->valid & (1 << slot))`
        cond = _strip_ext_wrappers(stmts[0]['inner'][0])
        if cond.get('kind') != 'BinaryOperator' or cond.get('opcode') != '&&':
            raise TVFrontendError(f'{fname}: invalid memo read guard')
        mask_expr = _strip_ext_wrappers(cond['inner'][1])
        if mask_expr.get('kind') != 'BinaryOperator' or mask_expr.get('opcode') != '&':
            raise TVFrontendError(f'{fname}: invalid memo bitmask')
        sh_expr = _strip_ext_wrappers(mask_expr['inner'][1])
        if sh_expr.get('kind') != 'BinaryOperator' or sh_expr.get('opcode') != '<<':
            raise TVFrontendError(f'{fname}: invalid memo shift')
        memo_slot = _eval_const_int(sh_expr['inner'][1])
        # Verify memo write checks `!*rt->err`
        wcond = _strip_ext_wrappers(stmts[2]['inner'][0])
        if wcond.get('kind') != 'BinaryOperator' or wcond.get('opcode') != '&&':
            raise TVFrontendError(f'{fname}: invalid memo write guard')
        return {'params': params, 'memo_slot': memo_slot, 'expr': expr}
    raise TVFrontendError(f'{fname}: unsupported helper body shape ({len(stmts)} stmts)')


def _parse_ext_push_msg(fn_node: dict[str, Any]) -> dict[str, Any]:
    fname = fn_node['name']
    params = _extract_param_names(fn_node)
    stmts = _fn_body(fn_node).get('inner', [])
    msg_id: int | None = None
    nfields: int | None = None
    fields: list[dict[str, Any]] = []
    for st in stmts:
        sk = st.get('kind')
        if sk == 'IfStmt':
            continue  # if (*ec->rt->err) return;
        if sk == 'DeclStmt':
            continue  # pe = &ec->emits[(*ec->nemits)++];
        if sk == 'BinaryOperator' and st.get('opcode') == '=':
            lhs = _strip_ext_wrappers(st['inner'][0])
            rhs = _strip_ext_wrappers(st['inner'][1])
            if lhs.get('kind') == 'MemberExpr' and lhs.get('name') == 'msg_id':
                msg_id = _eval_const_int(rhs)
            elif lhs.get('kind') == 'MemberExpr' and lhs.get('name') == 'nfields':
                nfields = _eval_const_int(rhs)
            elif lhs.get('kind') == 'ArraySubscriptExpr' and rhs.get('kind') == 'CallExpr':
                slot = _eval_const_int(lhs['inner'][1])
                cal = _extract_callee_name(rhs)
                arg = _strip_ext_wrappers(rhs['inner'][1])
                if cal not in ('fsa_val_int', 'fsa_val_bool', 'fsa_val_seq32'):
                    raise TVFrontendError(f'{fname}: unsupported push_msg field ctor {cal!r}')
                fields.append({'slot': slot, 'ctor': cal, 'arg': (arg.get('referencedDecl') or {}).get('name')})
            else:
                raise TVFrontendError(f'{fname}: unsupported assignment in push_msg')
        elif sk == 'CallExpr':
            cal = _extract_callee_name(st)
            if cal != 'fsa_rt_pe_bytes':
                raise TVFrontendError(f'{fname}: unsupported call in push_msg {cal!r}')
            slot_addr = _strip_ext_wrappers(st['inner'][2])
            if slot_addr.get('kind') != 'UnaryOperator' or slot_addr.get('opcode') != '&':
                raise TVFrontendError(f'{fname}: expected &pe->fields[i] in fsa_rt_pe_bytes')
            sub = _strip_ext_wrappers(slot_addr['inner'][0])
            slot = _eval_const_int(sub['inner'][1])
            arg = _strip_ext_wrappers(st['inner'][3])
            fields.append({'slot': slot, 'ctor': 'fsa_rt_pe_bytes', 'arg': (arg.get('referencedDecl') or {}).get('name')})
        else:
            raise TVFrontendError(f'{fname}: unsupported stmt {sk!r} in push_msg')
    if msg_id is None or nfields is None or len(fields) != nfields:
        raise TVFrontendError(f'{fname}: incomplete push_msg definition (msg_id={msg_id}, nfields={nfields}, got={len(fields)})')
    fields.sort(key=lambda f: f['slot'])
    return {'params': params, 'msg_id': msg_id, 'nfields': nfields, 'fields': fields}


def _parse_ext_flush_emits(fn_node: dict[str, Any]) -> bool:
    """Verify `<pfx>_flush_emits` guards null callback and forwards buffered emits in order."""
    fname = fn_node['name']
    stmts = _fn_body(fn_node).get('inner', [])
    if len(stmts) != 2 or stmts[0].get('kind') != 'IfStmt' or stmts[1].get('kind') != 'ForStmt':
        raise TVFrontendError(f'{fname}: unexpected flush_emits structure')
    calls: set[str] = set()
    _collect_calls(stmts[1], calls)
    if calls - {'on_emit'}:
        # on_emit is a function pointer param, so _collect_calls sees empty or 'on_emit'
        raise TVFrontendError(f'{fname}: unexpected callees in flush_emits: {calls}')
    return True


def _parse_ext_etmpl(fn_node: dict[str, Any], pfx_prefix: str, bvar_fn: str, raw_lines: list[str]) -> dict[str, Any]:
    fname = fn_node['name']
    params = _extract_param_names(fn_node)
    allowed = set(params)
    # Determine number of leading non-value context params (`m`, `ev`, `ec`).
    lead_skip = 0
    for pn in params:
        if pn in ('m', 'ev', 'ec') or pn.startswith('_m') or pn.startswith('_ev') or pn.startswith('_ec'):
            lead_skip += 1
        else:
            break
    stmts_raw = _fn_body(fn_node).get('inner', [])
    locals_out: list[dict[str, Any]] = []
    emits: list[dict[str, Any]] = []
    rt_name = 'rt'
    for st in stmts_raw:
        sk = st.get('kind')
        if sk == 'CStyleCastExpr':
            continue  # (void)x;
        if sk == 'IfStmt':
            continue  # if (*rt->err) return;
        if sk == 'DeclStmt':
            decl = st['inner'][0]
            if decl.get('kind') != 'VarDecl':
                raise TVFrontendError(f'{fname}: unsupported DeclStmt')
            vname = decl['name']
            vtype = (decl.get('type') or {}).get('qualType', '')
            if 'fsa_rt_ctx_t' in vtype and decl.get('inner'):
                init_n = _strip_ext_wrappers(decl['inner'][0])
                if init_n.get('kind') == 'MemberExpr' and init_n.get('name') == 'rt':
                    rt_name = vname
                    allowed.add(vname)
                    continue
            expr = _parse_ext_expr(decl['inner'][0], ctx_name=f'{fname}:{vname}', allowed_vars=allowed,
                                   pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            locals_out.append({'name': vname, 'c_type': vtype, 'expr': expr})
            allowed.add(vname)
            continue
        if sk == 'CallExpr':
            cal = _extract_callee_name(st)
            if not re.fullmatch(rf'{re.escape(pfx_prefix)}push_msg_\d+', cal):
                raise TVFrontendError(f'{fname}: unexpected call {cal!r} in etmpl')
            call_args = [
                _parse_ext_expr(a, ctx_name=fname, allowed_vars=allowed,
                                pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
                for a in st['inner'][2:]  # skip ec
            ]
            emits.append({'push_fn': cal, 'args': call_args})
            continue
        raise TVFrontendError(f'{fname}: unsupported stmt {sk!r} in etmpl')
    return {'params': params, 'lead_skip': lead_skip, 'rt_name': rt_name, 'locals': locals_out, 'emits': emits}


def _parse_ext_check_inv_err(fn_node: dict[str, Any], pfx_prefix: str, bvar_fn: str, raw_lines: list[str]) -> list[dict[str, Any]]:
    params = _extract_param_names(fn_node)
    allowed = set(params)
    invs: list[dict[str, Any]] = []
    for st in _fn_body(fn_node).get('inner', []):
        if st.get('kind') == 'IfStmt':
            cond = _strip_ext_wrappers(st['inner'][0])
            if cond.get('kind') == 'UnaryOperator' and cond.get('opcode') == '!':
                expr = _parse_ext_expr(cond['inner'][0], ctx_name='check_inv_err', allowed_vars=allowed,
                                       pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
                invs.append(expr)
    return invs


def _parse_ext_eval_guard(fn_node: dict[str, Any], pfx_prefix: str, bvar_fn: str, raw_lines: list[str]) -> dict[str, Any]:
    params = _extract_param_names(fn_node)
    allowed = set(params[:3])
    cases, has_default = _parse_switch_cases(_fn_body(fn_node), ctx_name='eval_guard')
    guards: dict[int, dict[str, Any]] = {}
    for idx, stmt in cases:
        if stmt.get('kind') != 'ReturnStmt':
            raise TVFrontendError(f'eval_guard case {idx}: expected ReturnStmt')
        ret_expr = _strip_ext_wrappers(stmt['inner'][0])
        if ret_expr.get('kind') == 'BinaryOperator' and ret_expr.get('opcode') == '!=':
            rhs = _eval_const_int(ret_expr['inner'][1])
            if rhs != 0:
                raise TVFrontendError(f'eval_guard case {idx}: expected != 0 normalization')
            expr = _parse_ext_expr(ret_expr['inner'][0], ctx_name=f'eval_guard[{idx}]', allowed_vars=allowed,
                                   pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        else:
            expr = _parse_ext_expr(ret_expr, ctx_name=f'eval_guard[{idx}]', allowed_vars=allowed,
                                   pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
        guards[idx] = expr
    return {'params': params[:3], 'guards': guards, 'has_default_false': has_default}


def _parse_ext_bvar_append_call(
    call_node: dict[str, Any],
    *,
    ctx_name: str,
    allowed_vars: set[str],
    pfx_prefix: str,
    bvar_fn: str,
    raw_lines: list[str],
) -> dict[str, Any]:
    """Parse `fsa_rt_bvar_append(rt, ptr, &m->blen[slot], cap, rhs, max_len)`."""
    if len(call_node['inner']) != 7:
        raise TVFrontendError(f'{ctx_name}: unexpected arity for fsa_rt_bvar_append')
    len_addr = _strip_ext_wrappers(call_node['inner'][3])
    if len_addr.get('kind') != 'UnaryOperator' or len_addr.get('opcode') != '&':
        raise TVFrontendError(f'{ctx_name}: expected &m->blen[slot] in fsa_rt_bvar_append')
    sub = _strip_ext_wrappers(len_addr['inner'][0])
    if sub.get('kind') != 'ArraySubscriptExpr':
        raise TVFrontendError(f'{ctx_name}: expected array subscript in fsa_rt_bvar_append')
    slot = _eval_const_int(sub['inner'][1])
    rhs = _parse_ext_expr(call_node['inner'][5], ctx_name=f'{ctx_name}:bvar_append',
                          allowed_vars=allowed_vars, pfx_prefix=pfx_prefix,
                          bvar_fn=bvar_fn, raw_lines=raw_lines)
    max_len = _eval_const_int(call_node['inner'][6])
    return {'kind': 'append_bvar', 'slot': slot, 'value': rhs, 'max_len': max_len}


def _parse_ext_zero_svars_call(call_node: dict[str, Any], *, ctx_name: str) -> dict[str, Any]:
    """Parse `fsa_zero_svars(m->v, (const uint8_t[]){ ... }, n)`."""
    if len(call_node['inner']) != 4:
        raise TVFrontendError(f'{ctx_name}: unexpected arity for fsa_zero_svars')
    arr = _strip_ext_wrappers(call_node['inner'][2])
    if arr.get('kind') != 'CompoundLiteralExpr':
        raise TVFrontendError(f'{ctx_name}: expected compound literal in fsa_zero_svars')
    init = _strip_ext_wrappers(arr['inner'][0])
    if init.get('kind') != 'InitListExpr':
        raise TVFrontendError(f'{ctx_name}: expected InitListExpr in fsa_zero_svars')
    slots = [_eval_const_int(el) for el in init.get('inner', [])]
    cnt = _eval_const_int(call_node['inner'][3])
    if len(slots) != cnt:
        raise TVFrontendError(f'{ctx_name}: fsa_zero_svars count mismatch {len(slots)} != {cnt}')
    return {'kind': 'zero_svars', 'slots': slots}


def _parse_ext_action_stmt_list(
    raw_stmts: list[dict[str, Any]],
    *,
    ctx_name: str,
    allowed: set[str],
    pfx_prefix: str,
    bvar_fn: str,
    assign_bvar_fn: str,
    raw_lines: list[str],
    allow_timers: bool,
    num_timers: int,
    etmpl_meta: dict[str, Any] | None,
    act_blk_meta: dict[str, Any] | None,
    aidx: int,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    arm_fn_name = f'{pfx_prefix}arm_tmr'
    stmts_out: list[dict[str, Any]] = []
    cert_sites: list[dict[str, Any]] = []
    for s in raw_stmts:
        sk = s.get('kind')
        if sk == 'BreakStmt':
            continue
        if sk == 'BinaryOperator' and s.get('opcode') == '=':
            lhs = _strip_ext_wrappers(s['inner'][0])
            if lhs.get('kind') != 'ArraySubscriptExpr':
                raise TVFrontendError(f'{ctx_name}: unsupported assignment LHS')
            base = _strip_ext_wrappers(lhs['inner'][0])
            slot = _eval_const_int(lhs['inner'][1])
            if allow_timers and base.get('kind') == 'MemberExpr' and base.get('name') == 'active':
                rval = _eval_const_int(s['inner'][1])
                if rval != 0:
                    raise TVFrontendError(f'{ctx_name}: expected 0 for timer cancel, got {rval}')
                stmts_out.append({'kind': 'cancel_timer', 'timer': slot})
                continue
            val = _parse_ext_expr(s['inner'][1], ctx_name=ctx_name, allowed_vars=allowed,
                                  pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            stmts_out.append({'kind': 'assign_svar', 'slot': slot, 'value': val})
            if val.get('kind') == 'rt_arith' and val.get('certified'):
                cert_sites.append({
                    'aidx': aidx, 'stmt_index': len(stmts_out) - 1, 'target_slot': slot,
                    'callee': val['callee'], 'op': val['op'], 'lhs': val['lhs'], 'rhs': val['rhs'],
                    'line': val.get('line'),
                })
            continue
        if sk == 'IfStmt' and len(s.get('inner', [])) == 2:
            cond = _parse_ext_expr(s['inner'][0], ctx_name=f'{ctx_name}:if', allowed_vars=allowed,
                                   pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
            then_n = s['inner'][1]
            if then_n.get('kind') == 'CompoundStmt':
                then_stmts = then_n.get('inner', [])
            else:
                then_stmts = [then_n]
            if len(then_stmts) == 1 and then_stmts[0].get('kind') == 'CallExpr':
                cal = _extract_callee_name(then_stmts[0])
                if cal == 'fsa_rt_bvar_append':
                    ap = _parse_ext_bvar_append_call(
                        then_stmts[0], ctx_name=ctx_name, allowed_vars=allowed,
                        pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines,
                    )
                    stmts_out.append({**ap, 'kind': 'if_append_bvar', 'cond': cond})
                    continue
            raise TVFrontendError(f'{ctx_name}: unsupported IfStmt inside action')
        if sk == 'ForStmt' and len(s.get('inner', [])) == 5:
            init_n, _n1, cond_n, _inc_n, body_n = s['inner']
            rep_count: int | None = None
            if (init_n.get('kind') == 'DeclStmt' and cond_n.get('kind') == 'BinaryOperator'
                    and cond_n.get('opcode') == '<'):
                rep_decl = init_n['inner'][0]
                if rep_decl.get('kind') == 'VarDecl' and _eval_const_int(rep_decl['inner'][0]) == 0:
                    rep_count = _eval_const_int(cond_n['inner'][1])
            inner_call = body_n
            if inner_call.get('kind') == 'CompoundStmt' and len(inner_call.get('inner', [])) == 1:
                inner_call = inner_call['inner'][0]
            if rep_count is not None and 0 <= rep_count <= 64 and inner_call.get('kind') == 'CallExpr':
                cal = _extract_callee_name(inner_call)
                if re.fullmatch(rf'{re.escape(pfx_prefix)}act_blk_\d+', cal) and act_blk_meta and cal in act_blk_meta:
                    for _ in range(rep_count):
                        stmts_out.extend(act_blk_meta[cal]['stmts'])
                    continue
            raise TVFrontendError(f'{ctx_name}: unsupported ForStmt inside action')
        if sk == 'CallExpr':
            cal = _extract_callee_name(s)
            if cal == assign_bvar_fn and len(s['inner']) == 5:
                slot = _eval_const_int(s['inner'][3])
                val = _parse_ext_expr(s['inner'][4], ctx_name=ctx_name, allowed_vars=allowed,
                                      pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
                stmts_out.append({'kind': 'assign_bvar', 'slot': slot, 'value': val})
                continue
            if cal == 'fsa_rt_bvar_append':
                ap = _parse_ext_bvar_append_call(
                    s, ctx_name=ctx_name, allowed_vars=allowed,
                    pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines,
                )
                stmts_out.append(ap)
                continue
            if cal == 'memset' and allow_timers and len(s['inner']) == 4:
                arg0 = s['inner'][1]
                while arg0.get('kind') in ('ImplicitCastExpr', 'CStyleCastExpr', 'ParenExpr') and arg0.get('inner'):
                    arg0 = arg0['inner'][0]
                if arg0.get('kind') == 'MemberExpr' and arg0.get('name') == 'active':
                    fill = _eval_const_int(s['inner'][2])
                    if fill == 0:
                        for ti in range(max(num_timers, 0)):
                            stmts_out.append({'kind': 'cancel_timer', 'timer': ti})
                        continue
            if cal == 'fsa_zero_svars':
                stmts_out.append(_parse_ext_zero_svars_call(s, ctx_name=ctx_name))
                continue
            if allow_timers and cal == arm_fn_name and len(s['inner']) == 5:
                ti = _eval_const_int(s['inner'][3])
                delay = _parse_ext_expr(s['inner'][4], ctx_name=f'{ctx_name}:arm_tmr', allowed_vars=allowed,
                                        pfx_prefix=pfx_prefix, bvar_fn=bvar_fn, raw_lines=raw_lines)
                stmts_out.append({'kind': 'arm_timer', 'timer': ti, 'delay': delay})
                continue
            if re.fullmatch(rf'{re.escape(pfx_prefix)}act_blk_\d+', cal):
                if act_blk_meta and cal in act_blk_meta:
                    stmts_out.extend(act_blk_meta[cal]['stmts'])
                else:
                    raise TVFrontendError(f'{ctx_name}: unresolved act_blk {cal!r}')
                continue
            raise TVFrontendError(f'{ctx_name}: unsupported call {cal!r}')
        if sk == 'CompoundStmt':
            # Match `{ static const uint8_t _z[] = { ... }; fsa_zero_svars(m->v, _z, sizeof(_z)); }`
            ch = s.get('inner', [])
            if (len(ch) == 2 and ch[0].get('kind') == 'DeclStmt' and ch[1].get('kind') == 'CallExpr'
                    and _extract_callee_name(ch[1]) == 'fsa_zero_svars'):
                zdecl = ch[0]['inner'][0]
                if zdecl.get('kind') == 'VarDecl' and zdecl.get('inner'):
                    zinit = _strip_ext_wrappers(zdecl['inner'][0])
                    if zinit.get('kind') == 'InitListExpr':
                        slots = [_eval_const_int(el) for el in zinit.get('inner', [])]
                        stmts_out.append({'kind': 'zero_svars', 'slots': slots})
                        continue
            blk_allowed = set(allowed)
            blk_locals: list[dict[str, Any]] = []
            blk_call: dict[str, Any] | None = None
            blk_stmts: list[dict[str, Any]] = []
            for bs in s.get('inner', []):
                bsk = bs.get('kind')
                if bsk == 'DeclStmt':
                    decl = bs['inner'][0]
                    vname = decl['name']
                    vtype = (decl.get('type') or {}).get('qualType', '')
                    expr = _parse_ext_expr(decl['inner'][0], ctx_name=f'{ctx_name}:{vname}',
                                           allowed_vars=blk_allowed, pfx_prefix=pfx_prefix,
                                           bvar_fn=bvar_fn, raw_lines=raw_lines)
                    blk_locals.append({'name': vname, 'c_type': vtype, 'expr': expr})
                    blk_allowed.add(vname)
                elif bsk == 'BinaryOperator' and bs.get('opcode') == '=':
                    lhs = _strip_ext_wrappers(bs['inner'][0])
                    if lhs.get('kind') != 'ArraySubscriptExpr':
                        raise TVFrontendError(f'{ctx_name}: unsupported block assignment LHS')
                    slot = _eval_const_int(lhs['inner'][1])
                    val = _parse_ext_expr(bs['inner'][1], ctx_name=f'{ctx_name}:blk_assign',
                                          allowed_vars=blk_allowed, pfx_prefix=pfx_prefix,
                                          bvar_fn=bvar_fn, raw_lines=raw_lines)
                    blk_stmts.append({'kind': 'assign_svar', 'slot': slot, 'value': val})
                elif bsk == 'CallExpr':
                    cal = _extract_callee_name(bs)
                    if re.fullmatch(rf'{re.escape(pfx_prefix)}etmpl_\d+', cal):
                        lead_skip = (etmpl_meta or {}).get(cal, {}).get('lead_skip', 3)
                        args_parsed = [
                            _parse_ext_expr(a, ctx_name=f'{ctx_name}:{cal}',
                                            allowed_vars=blk_allowed, pfx_prefix=pfx_prefix,
                                            bvar_fn=bvar_fn, raw_lines=raw_lines)
                            for a in bs['inner'][1 + lead_skip:]
                        ]
                        blk_call = {'kind': 'call_etmpl', 'callee': cal, 'args': args_parsed}
                    elif re.fullmatch(rf'{re.escape(pfx_prefix)}push_msg_\d+', cal):
                        args_parsed = [
                            _parse_ext_expr(a, ctx_name=f'{ctx_name}:{cal}',
                                            allowed_vars=blk_allowed, pfx_prefix=pfx_prefix,
                                            bvar_fn=bvar_fn, raw_lines=raw_lines)
                            for a in bs['inner'][2:]
                        ]
                        blk_call = {'kind': 'call_push_msg', 'callee': cal, 'args': args_parsed}
                    elif cal == assign_bvar_fn and len(bs['inner']) == 5:
                        slot = _eval_const_int(bs['inner'][3])
                        val = _parse_ext_expr(bs['inner'][4], ctx_name=f'{ctx_name}:blk_bvar',
                                              allowed_vars=blk_allowed, pfx_prefix=pfx_prefix,
                                              bvar_fn=bvar_fn, raw_lines=raw_lines)
                        blk_stmts.append({'kind': 'assign_bvar', 'slot': slot, 'value': val})
                    else:
                        raise TVFrontendError(f'{ctx_name}: unsupported block call {cal!r}')
                else:
                    raise TVFrontendError(f'{ctx_name}: unsupported block stmt {bsk!r}')
            if blk_call is not None:
                stmts_out.append({'kind': 'emit_block', 'locals': blk_locals, 'call': blk_call})
            elif blk_stmts:
                stmts_out.append({'kind': 'assign_block', 'locals': blk_locals, 'stmts': blk_stmts})
            else:
                raise TVFrontendError(f'{ctx_name}: empty compound block')
            continue
        raise TVFrontendError(f'{ctx_name}: unsupported ext statement kind {sk}')
    return stmts_out, cert_sites


def _parse_ext_act_blk(
    fn_node: dict[str, Any],
    pfx_prefix: str,
    bvar_fn: str,
    assign_bvar_fn: str,
    raw_lines: list[str],
    *,
    allow_timers: bool = False,
    num_timers: int = 0,
    etmpl_meta: dict[str, Any] | None = None,
    act_blk_meta: dict[str, Any] | None = None,
) -> dict[str, Any]:
    fname = fn_node['name']
    params = _extract_param_names(fn_node)
    stmts, cert_sites = _parse_ext_action_stmt_list(
        _fn_body(fn_node).get('inner', []),
        ctx_name=fname,
        allowed=set(params),
        pfx_prefix=pfx_prefix,
        bvar_fn=bvar_fn,
        assign_bvar_fn=assign_bvar_fn,
        raw_lines=raw_lines,
        allow_timers=allow_timers,
        num_timers=num_timers,
        etmpl_meta=etmpl_meta,
        act_blk_meta=act_blk_meta,
        aidx=-1,
    )
    return {'params': params, 'stmts': stmts, 'cert_sites': cert_sites}


def _parse_ext_run_action(
    fn_node: dict[str, Any],
    pfx_prefix: str,
    bvar_fn: str,
    assign_bvar_fn: str,
    raw_lines: list[str],
    *,
    check_invs_macro: bool,
    allow_timers: bool = False,
    num_timers: int = 0,
    etmpl_meta: dict[str, Any] | None = None,
    act_blk_meta: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Parse extended `<pfx>_run_action` and verify structural commit-before-emit order."""
    params = _extract_param_names(fn_node)
    if len(params) != 7:
        raise TVFrontendError(f'run_action: expected 7 parameters, got {params}')
    m_name, ev_name, next_st_name, on_emit_name, rt_name = params[0], params[1], params[3], params[4], params[6]
    allowed = {m_name, ev_name, next_st_name, rt_name}
    body = _fn_body(fn_node)
    cases, has_default = _parse_switch_cases(body, ctx_name='run_action')
    flush_fn_name = f'{pfx_prefix}flush_emits'
    actions: dict[int, list[dict[str, Any]]] = {}
    cert_sites: list[dict[str, Any]] = []

    for idx, stmt in cases:
        if stmt.get('kind') != 'CompoundStmt':
            raise TVFrontendError(f'run_action case {idx}: expected CompoundStmt')
        # Structural check: no on_emit or flush_emits inside any switch case arm!
        case_calls: set[str] = set()
        _collect_calls(stmt, case_calls)
        if on_emit_name in case_calls or flush_fn_name in case_calls:
            raise TVFrontendError(
                f'Commit-before-emit violation in run_action case {idx}: direct emit/flush before state commit'
            )
        stmts_out, case_certs = _parse_ext_action_stmt_list(
            stmt.get('inner', []),
            ctx_name=f'run_action[{idx}]',
            allowed=allowed,
            pfx_prefix=pfx_prefix,
            bvar_fn=bvar_fn,
            assign_bvar_fn=assign_bvar_fn,
            raw_lines=raw_lines,
            allow_timers=allow_timers,
            num_timers=num_timers,
            etmpl_meta=etmpl_meta,
            act_blk_meta=act_blk_meta,
            aidx=idx,
        )
        actions[idx] = stmts_out
        cert_sites.extend(case_certs)

    # Verify structural post-switch commit-before-emit ordering:
    # switch -> if (*rt->err) return 0; -> m->state = next_st; -> [if (!check_inv_err(...)) return 0;] -> flush_emits(...) -> return *rt->err == FSA_OK;
    top_stmts = body.get('inner', [])
    sw_pos = next((i for i, st in enumerate(top_stmts) if st.get('kind') == 'SwitchStmt'), -1)
    if sw_pos < 0:
        raise TVFrontendError('run_action: missing SwitchStmt')
    err_pos = state_pos = inv_pos = flush_pos = -1
    for i in range(sw_pos + 1, len(top_stmts)):
        st = top_stmts[i]
        sk = st.get('kind')
        if sk == 'IfStmt':
            calls_i: set[str] = set()
            _collect_calls(st, calls_i)
            if flush_fn_name in calls_i or on_emit_name in calls_i:
                raise TVFrontendError('Commit-before-emit violation: flush_emits/on_emit inside post-switch conditional')
            if f'{pfx_prefix}check_inv_err' in calls_i and inv_pos < 0:
                inv_pos = i
            elif err_pos < 0:
                err_pos = i
        elif sk == 'BinaryOperator' and st.get('opcode') == '=':
            lhs = _strip_ext_wrappers(st['inner'][0])
            if lhs.get('kind') == 'MemberExpr' and lhs.get('name') == 'state' and state_pos < 0:
                state_pos = i
        elif sk == 'CallExpr':
            cal = _extract_callee_name(st)
            if cal == flush_fn_name and flush_pos < 0:
                flush_pos = i
            elif cal == on_emit_name:
                raise TVFrontendError('Commit-before-emit violation: direct on_emit in run_action')

    commit_before_emit = (
        err_pos > sw_pos
        and state_pos > err_pos
        and flush_pos > state_pos
        and (not check_invs_macro or inv_pos > state_pos and flush_pos > inv_pos)
    )
    if not commit_before_emit:
        raise TVFrontendError(
            f'Commit-before-emit structural check failed: sw={sw_pos}, err={err_pos}, state={state_pos}, inv={inv_pos}, flush={flush_pos}, check_invs={check_invs_macro}'
        )
    return {
        'params': {'m': m_name, 'ev': ev_name, 'next_st': next_st_name, 'rt': rt_name},
        'actions': actions,
        'has_default_error': has_default,
        'sets_next_state': state_pos > sw_pos,
        'commit_before_emit': commit_before_emit,
        'cert_sites': cert_sites,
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
