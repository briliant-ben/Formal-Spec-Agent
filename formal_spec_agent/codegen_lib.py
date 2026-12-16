"""High-performance, zero-copy C99 static-library backend (`c99-lib-v1`)."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys

from . import evidence
from protocol_lab.codegen import (
    KINDS,
    Unsupported,
    admit,
    cstr,
    dynamic_text,
    integer,
    string_literals,
)
from protocol_lab.typed_dag import _project
from protocol_lab.ir import infer as ir_infer, load, model_files
from protocol_lab.model_identity import model_hash

HERE = Path(__file__).resolve().parent
BACKEND_NAME = 'c99-lib-v1'
DEFAULT_BYTE_CAP = 2048
DEFAULT_ARENA_CAP = 16384
MAX_BYTE_CAP = 65535
TEXT_CAP = 4096
TEXT_POOL_CAP = 64


def _rfc1071_checksum16(bs):
    acc = 0
    n = len(bs)
    i = 0
    while i + 1 < n:
        acc += (bs[i] << 8) | bs[i + 1]
        i += 2
    if i < n:
        acc += bs[i] << 8
    while acc >> 16:
        acc = (acc & 0xFFFF) + (acc >> 16)
    return 0xFFFF - acc


def _fold_eval_const(expr, byte_cap):
    """If pure constant IR expression evaluates statically without error, return literal value; else None."""
    if type(expr) is bool:
        return expr
    if type(expr) is int:
        return expr
    if isinstance(expr, dict):
        if 'bytes' in expr and len(expr) == 1:
            bs = expr['bytes']
            return tuple(bs) if len(bs) <= byte_cap else None
        if 'op' not in expr:
            return None
        op = expr['op']
        args = expr['args']
        if op == 'bytes_concat':
            out = []
            for a in args:
                v = _fold_eval_const(a, byte_cap)
                if not isinstance(v, tuple):
                    return None
                if len(out) + len(v) > byte_cap:
                    return None
                out.extend(v)
            return tuple(out)
        vals = [_fold_eval_const(a, byte_cap) for a in args]
        if any(v is None for v in vals):
            return None
        a0 = vals[0]
        a1 = vals[1] if len(vals) > 1 else None
        a2 = vals[2] if len(vals) > 2 else None
        if op in ('add', 'sub', 'mul') and type(a0) is int and type(a1) is int:
            val = (a0 + a1) if op == 'add' else ((a0 - a1) if op == 'sub' else (a0 * a1))
            return val if -(1 << 62) <= val <= (1 << 62) else None
        if op == 'min' and type(a0) is int and type(a1) is int:
            return a0 if a0 <= a1 else a1
        if op in ('eq', 'ne', 'le', 'ge') and type(a0) is int and type(a1) is int:
            if op == 'eq':
                return a0 == a1
            if op == 'ne':
                return a0 != a1
            return (a0 <= a1) if op == 'le' else (a0 >= a1)
        if op in ('eq', 'ne') and isinstance(a0, tuple) and isinstance(a1, tuple):
            return (a0 == a1) if op == 'eq' else (a0 != a1)
        if op == 'not' and type(a0) is bool:
            return not a0
        if op == 'and' and type(a0) is bool and type(a1) is bool:
            return a0 and a1
        if op == 'or' and type(a0) is bool and type(a1) is bool:
            return a0 or a1
        if op == 'implies' and type(a0) is bool and type(a1) is bool:
            return (not a0) or a1
        if op == 'ite' and type(a0) is bool:
            return a1 if a0 else a2
        if op == 'bytes_len' and isinstance(a0, tuple):
            return len(a0)
        if op == 'bytes_at_or_zero' and isinstance(a0, tuple) and type(a1) is int:
            return a0[a1] if 0 <= a1 < len(a0) else 0
        if op == 'bytes_slice' and isinstance(a0, tuple) and type(a1) is int and type(a2) is int:
            start = 0 if a1 < 0 else (len(a0) if a1 > len(a0) else a1)
            avail = len(a0) - start
            cnt = 0 if a2 < 0 else (avail if a2 > avail else a2)
            return a0[start:start + cnt]
        if op == 'bytes_pack8_mod' and type(a0) is int and byte_cap >= 1:
            return (a0 & 0xFF,)
        if op == 'bytes_pack16be_mod' and type(a0) is int and byte_cap >= 2:
            return ((a0 >> 8) & 0xFF, a0 & 0xFF)
        if op == 'bytes_pack32be_mod' and type(a0) is int and byte_cap >= 4:
            return ((a0 >> 24) & 0xFF, (a0 >> 16) & 0xFF, (a0 >> 8) & 0xFF, a0 & 0xFF)
        if op == 'bytes_internet_checksum16' and isinstance(a0, tuple):
            return _rfc1071_checksum16(a0)
    return None


def _match_pack_at_raw(node, byte_cap):
    if not (isinstance(node, dict) and node.get('op') == 'bytes_at_or_zero'):
        return None
    buf, off = node['args']
    k = _fold_eval_const(off, byte_cap)
    if type(k) is not int or k < 0:
        return None
    if not (isinstance(buf, dict) and 'op' in buf):
        return None
    bop = buf['op']
    if bop == 'bytes_pack8_mod' and byte_cap >= 1 and k == 0:
        return (8, 0, buf['args'][0])
    if bop == 'bytes_pack16be_mod' and byte_cap >= 2 and k in (0, 1):
        return (16, k, buf['args'][0])
    if bop == 'bytes_pack32be_mod' and byte_cap >= 4 and k in (0, 1, 2, 3):
        return (32, k, buf['args'][0])
    return None


def _render_pack_at_c(width, k, xc):
    if width == 8:
        return f'((int64_t)((uint8_t)({xc})))'
    if width == 16:
        if k == 0:
            return f'((int64_t)(((uint16_t)({xc})) >> 8))'
        return f'((int64_t)(((uint16_t)({xc})) & 0xFFU))'
    shift = (3 - k) * 8
    if shift == 0:
        return f'((int64_t)(((uint32_t)({xc})) & 0xFFU))'
    return f'((int64_t)((((uint32_t)({xc})) >> {shift}) & 0xFFU))'


def _sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _sanitize_ident(text, upper=False):
    ident = re.sub(r'[^A-Za-z0-9]+', '_', text).strip('_')
    if not ident:
        ident = 'x'
    if ident[0].isdigit():
        ident = 'm_' + ident
    return ident.upper() if upper else ident.lower()


def _extract_eq_constraints(expr, model, strings):
    """Return {var_name: int64_const} from pure top-level `and` + `eq(var, literal)` guards."""
    out = {}

    def scalar_const(node):
        if type(node) is bool:
            return 1 if node else 0
        if type(node) is int:
            return node
        if type(node) is str:
            return strings.index(node)
        if type(node) is dict and set(node) == {'seq'}:
            return node['seq']
        return None

    def walk(node):
        if type(node) is not dict:
            return
        op = node.get('op')
        if op == 'and':
            for arg in node['args']:
                walk(arg)
            return
        if op == 'eq' and len(node['args']) == 2:
            a, b = node['args']
            for var_side, lit_side in ((a, b), (b, a)):
                if type(var_side) is dict and set(var_side) == {'var'}:
                    vname = var_side['var']
                    if model['variables'][vname]['type'] == 'bytes':
                        continue
                    cval = scalar_const(lit_side)
                    if cval is not None:
                        # Contradictory equality constraints keep the first safely ignored only if needed;
                        # store None sentinel if same variable must equal two distinct values.
                        if vname in out and out[vname] != cval:
                            out[vname] = None
                        else:
                            out[vname] = cval

    walk(expr)
    return {k: v for k, v in out.items() if v is not None}


def _partition_rules(rule_indices, constraints_by_rule, used_vars, min_leaf=4):
    """Build a sound discriminator tree over `rule_indices` preserving full fallback coverage."""
    if len(rule_indices) <= min_leaf:
        return ('leaf', list(rule_indices))

    best_var = None
    best_score = None
    candidate_vars = sorted({
        v for idx in rule_indices for v in constraints_by_rule[idx] if v not in used_vars
    })
    for v in candidate_vars:
        buckets = defaultdict(list)
        unconstrained = []
        for idx in rule_indices:
            if v in constraints_by_rule[idx]:
                buckets[constraints_by_rule[idx][v]].append(idx)
            else:
                unconstrained.append(idx)
        if len(buckets) < 2 and not unconstrained:
            continue
        if len(buckets) >= 2:
            # Prefer variables that leave fewest rules unconstrained and partition well.
            max_bucket = max(len(b) + len(unconstrained) for b in buckets.values())
            score = (len(unconstrained), max_bucket, -len(buckets), v)
            if best_score is None or score < best_score:
                best_score = score
                best_var = v

    if best_var is None:
        return ('leaf', list(rule_indices))

    buckets = defaultdict(list)
    unconstrained = []
    for idx in rule_indices:
        if best_var in constraints_by_rule[idx]:
            buckets[constraints_by_rule[idx][best_var]].append(idx)
        else:
            unconstrained.append(idx)

    # Preserve declaration order inside every case branch by filtering original `rule_indices`.
    next_used = used_vars | {best_var}
    unc_set = set(unconstrained)
    cases = []
    for val in sorted(buckets):
        allowed = set(buckets[val]) | unc_set
        branch_rules = [idx for idx in rule_indices if idx in allowed]
        cases.append((val, _partition_rules(branch_rules, constraints_by_rule, next_used, min_leaf)))
    default_node = _partition_rules(unconstrained, constraints_by_rule, next_used, min_leaf) if unconstrained else ('empty', [])
    return ('switch', best_var, cases, default_node)


_OVF_FREE_LIM = (1 << 62)


def _raw_concat_leaves(node):
    if isinstance(node, dict) and node.get('op') == 'bytes_concat':
        return _raw_concat_leaves(node['args'][0]) + _raw_concat_leaves(node['args'][1])
    return [node]


def _expr_refs_var(node, var_name):
    if isinstance(node, dict):
        if set(node) == {'var'}:
            return node['var'] == var_name
        if 'op' in node:
            return any(_expr_refs_var(a, var_name) for a in node['args'])
    return False


def _match_bvar_append_core(node, var_name, byte_cap):
    """Match `bytes_slice(bytes_concat(var(v), rhs), 0, K)` or `bytes_concat(var(v), rhs)`."""
    if not isinstance(node, dict):
        return None
    op = node.get('op')
    max_k = byte_cap
    cat_node = node
    if op == 'bytes_slice':
        base, soff, slen = node['args']
        off_c = _fold_eval_const(soff, byte_cap)
        len_c = _fold_eval_const(slen, byte_cap)
        if type(off_c) is not int or off_c != 0 or type(len_c) is not int or not (0 <= len_c <= byte_cap):
            return None
        cat_node = base
        max_k = len_c
    if not (isinstance(cat_node, dict) and cat_node.get('op') == 'bytes_concat'):
        return None
    lhs, rhs = cat_node['args']
    if not (isinstance(lhs, dict) and set(lhs) == {'var'} and lhs['var'] == var_name):
        return None
    if _expr_refs_var(rhs, var_name):
        return None
    return (rhs, max_k)


def _match_bvar_append(node, var_name, byte_cap):
    """Match direct or conditional `bvar` append, returning `(cond_or_None, rhs, max_k)`."""
    core = _match_bvar_append_core(node, var_name, byte_cap)
    if core is not None:
        return (None, core[0], core[1])
    if isinstance(node, dict) and node.get('op') == 'ite':
        cond, t_br, f_br = node['args']
        is_self_f = isinstance(f_br, dict) and set(f_br) == {'var'} and f_br['var'] == var_name
        is_self_t = isinstance(t_br, dict) and set(t_br) == {'var'} and t_br['var'] == var_name
        if is_self_f:
            ct = _match_bvar_append_core(t_br, var_name, byte_cap)
            if ct is not None:
                return (cond, ct[0], ct[1])
        elif is_self_t:
            cf = _match_bvar_append_core(f_br, var_name, byte_cap)
            if cf is not None:
                return ({'op': 'not', 'args': [cond]}, cf[0], cf[1])
    return None


def _match_sub_if_ge(node):
    """Match `ite(ge(a, c), sub(a, c), a)` for constant integer `c > 0`."""
    if not (isinstance(node, dict) and node.get('op') == 'ite'):
        return None
    cond, t_br, f_br = node['args']
    if not (isinstance(cond, dict) and cond.get('op') == 'ge'):
        return None
    a, c = cond['args']
    if type(c) is not int or c <= 0:
        return None
    if f_br == a and isinstance(t_br, dict) and t_br.get('op') == 'sub' and t_br['args'] == [a, c]:
        return (a, c)
    return None


def _match_pow2_mod_chain(node):
    """Collapse cascading power-of-2 conditional subtracts into `(base, mask)` when proven in range."""
    cs = []
    cur = node
    while True:
        m = _match_sub_if_ge(cur)
        if m is None:
            break
        cur, c = m
        cs.append(c)
    if not cs:
        return None
    c0 = cs[0]
    if c0 <= 0 or (c0 & (c0 - 1)) != 0:
        return None
    for idx in range(1, len(cs)):
        if cs[idx] != 2 * cs[idx - 1]:
            return None
    p_hi = cs[-1]
    bounds = _expr_int_bounds(cur)
    if bounds is None or bounds[0] < 0 or bounds[1] >= 2 * p_hi:
        return None
    return (cur, c0 - 1)


def _expr_int_bounds(e, var_bounds=None):
    """Return conservative `(lo, hi)` bounds within `[-2^62, 2^62]`, or None."""
    if type(e) is bool:
        return (0, 1)
    if type(e) is int:
        return (e, e) if -_OVF_FREE_LIM <= e <= _OVF_FREE_LIM else None
    if not isinstance(e, dict):
        return None
    if 'seq' in e:
        return (0, 0xFFFFFFFF)
    if var_bounds is not None and set(e) == {'var'} and e['var'] in var_bounds:
        lo, hi = var_bounds[e['var']]
        if -_OVF_FREE_LIM <= lo and hi <= _OVF_FREE_LIM:
            return (lo, hi)
        return None
    if 'op' not in e:
        return None
    op = e['op']
    args = e['args']
    if op in ('bytes_len', 'bytes_internet_checksum16'):
        return (0, 65535)
    if op == 'bytes_at_or_zero':
        a0, a1 = args
        idx_c = _fold_eval_const(a1, 65535) if isinstance(a1, dict) else a1
        if (isinstance(a0, dict) and a0.get('op') == 'bytes_pack16be_mod'
                and type(idx_c) is int and idx_c == 0):
            bx = _expr_int_bounds(a0['args'][0], var_bounds)
            if bx is not None and 0 <= bx[0] and bx[1] <= 65535:
                return (bx[0] >> 8, bx[1] >> 8)
        return (0, 255)
    if op in ('seq_distance', 'seq_add'):
        return (0, 0xFFFFFFFF)
    if op in ('eq', 'ne', 'le', 'ge', 'and', 'or', 'not', 'implies', 'seq_lt', 'seq_le', 'seq_comparable'):
        return (0, 1)
    if op == 'ite':
        pm = _match_pow2_mod_chain(e)
        if pm is not None:
            return (0, pm[1])
        sg = _match_sub_if_ge(e)
        if sg is not None:
            ba = _expr_int_bounds(sg[0], var_bounds)
            if ba is not None and ba[0] >= 0:
                c = sg[1]
                return (0, max(ba[1] - c, c - 1))
    bs = [_expr_int_bounds(a, var_bounds) for a in args]
    if op == 'min':
        if bs[0] is not None and bs[1] is not None:
            return (min(bs[0][0], bs[1][0]), min(bs[0][1], bs[1][1]))
        return None
    if op == 'ite':
        if bs[1] is not None and bs[2] is not None:
            return (min(bs[1][0], bs[2][0]), max(bs[1][1], bs[2][1]))
        return None
    if op == 'add' and bs[0] is not None and bs[1] is not None:
        lo, hi = bs[0][0] + bs[1][0], bs[0][1] + bs[1][1]
        if -_OVF_FREE_LIM <= lo and hi <= _OVF_FREE_LIM:
            return (lo, hi)
        return None
    if op == 'sub' and bs[0] is not None and bs[1] is not None:
        lo, hi = bs[0][0] - bs[1][1], bs[0][1] - bs[1][0]
        if -_OVF_FREE_LIM <= lo and hi <= _OVF_FREE_LIM:
            return (lo, hi)
        return None
    if op == 'mul' and bs[0] is not None and bs[1] is not None:
        ps = (bs[0][0] * bs[1][0], bs[0][0] * bs[1][1], bs[0][1] * bs[1][0], bs[0][1] * bs[1][1])
        lo, hi = min(ps), max(ps)
        if -_OVF_FREE_LIM <= lo and hi <= _OVF_FREE_LIM:
            return (lo, hi)
        return None
    return None


def _collect_var_refs(node):
    if isinstance(node, dict):
        if set(node) == {'var'}:
            return {node['var']}
        if 'op' in node:
            out = set()
            for a in node['args']:
                out |= _collect_var_refs(a)
            return out
    return set()


def render(model, *, prefix='fsa_proto', byte_cap=DEFAULT_BYTE_CAP, arena_cap=DEFAULT_ARENA_CAP,
           fast_dispatch=False, debug_names=False, shared_runtime=False, byte_var_caps=None,
           config_header=None, cert_var_bounds=None, cert_invariants=None):
    """Render `(header_text, source_text, metadata)` for an admitted Protocol IR model."""
    admit(model, allow_locals=True)
    public_events = model['events']
    infer = ir_infer
    if model["ir_version"] in ("0.6", "0.7"):
        projection = _project(model, separate_roots=True)
        model, infer = projection.model, projection.kind
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', prefix):
        raise Unsupported(f'Invalid C symbol prefix: {prefix}')
    if config_header is not None:
        if not isinstance(config_header, str) or not re.fullmatch(r'[A-Za-z0-9_./-]+', config_header):
            raise Unsupported(f'Invalid config_header path: {config_header!r}')
    if not (1 <= byte_cap <= MAX_BYTE_CAP):
        raise Unsupported(f'byte_cap must be 1..{MAX_BYTE_CAP}')
    if arena_cap < 512:
        raise Unsupported('arena_cap must be >= 512 bytes')

    elision_log = {}

    def _record_cert_elision(op_name, expr_node, event_name):
        eid = (id(expr_node), event_name)
        if eid in elision_log:
            return
        refs = sorted(v for v in _collect_var_refs(expr_node) if cert_var_bounds and v in cert_var_bounds)
        invs = sorted({
            inv
            for v in refs
            for inv in (cert_invariants or {}).get(v, ())
        })
        elision_log[eid] = {'op': op_name, 'vars': refs, 'invariants': invs}

    pfx = prefix.lower()
    PFX = prefix.upper()
    states = model['states']
    variables = list(model['variables'])
    byte_vars = [n for n, v in model['variables'].items() if v['type'] == 'bytes']
    scalar_vars = [n for n, v in model['variables'].items() if v['type'] != 'bytes']
    if byte_var_caps is not None:
        if not isinstance(byte_var_caps, dict):
            raise Unsupported('byte_var_caps must be a dict mapping byte var names to caps')
        for k, v in byte_var_caps.items():
            if k not in byte_vars:
                raise Unsupported(f'Unknown byte variable in byte_var_caps: {k}')
            if type(v) is not int or not (1 <= v <= byte_cap):
                raise Unsupported(f'Invalid cap for byte variable {k}: {v} (must be 1..{byte_cap})')
    bvar_caps = [
        int(byte_var_caps[n]) if (byte_var_caps and n in byte_var_caps) else byte_cap
        for n in byte_vars
    ]
    bvar_offs = []
    _boff = 0
    for _bc in bvar_caps:
        bvar_offs.append(_boff)
        _boff += _bc
    bpool_bytes = _boff
    packed_bpool = bool(byte_var_caps) and any(c < byte_cap for c in bvar_caps)
    events = list(model['events'])
    timers = list(model['timers'])
    messages = list(model['messages'])
    strings = string_literals(model)
    has_text = dynamic_text(model)
    if has_text:
        for s in strings:
            if len(s.encode('utf-8')) > TEXT_CAP:
                raise Unsupported(f'String literal exceeds TEXT_CAP={TEXT_CAP}')

    nsv = len(scalar_vars)
    nb = len(byte_vars)
    nt = len(timers)
    max_emits = max(
        (sum(1 for a in r['actions'] if next(iter(a)) in ('emit', 'emit_if')) for r in model['transitions']),
        default=0,
    )
    max_msg_fields = max((len(spec['fields']) for spec in model['messages'].values()), default=0)

    def unique_enum_names(names, kind_tag):
        used = {}
        out = []
        for idx, name in enumerate(names):
            base = f'{PFX}_{kind_tag}_{_sanitize_ident(name, upper=True)}'
            if base in used:
                base = f'{base}_{idx}'
            used[base] = True
            out.append((name, idx, base))
        return out

    state_enums = unique_enum_names(states, 'STATE')
    ev_enums = unique_enum_names(events, 'EV')
    msg_enums = unique_enum_names(messages, 'MSG')
    timer_enums = unique_enum_names(timers, 'TIMER')
    svar_enums = unique_enum_names(scalar_vars, 'SVAR')
    bvar_enums = unique_enum_names(byte_vars, 'BVAR')
    str_enums = unique_enum_names([s or 'EMPTY' for s in strings], 'STR')

    def _bvar_cap_macro(bi):
        if packed_bpool:
            return f'{bvar_enums[bi][2]}_CAP'
        return f'{bvar_caps[bi]}U'

    def _bvar_expr(m_ptr, bi):
        if packed_bpool:
            return f'({m_ptr}->bpool + {PFX}_BVAR_OFF_{bi})' if bi else f'{m_ptr}->bpool'
        return f'{m_ptr}->bdata[{bi}]'

    byte_lits = {}
    lit_bytes_by_sym = {}
    byte_lit_order = []

    def intern_byte_lit(vals):
        key = tuple(vals)
        if not key:
            return None
        if len(key) > byte_cap:
            raise Unsupported(f'Byte literal length {len(key)} exceeds byte_cap={byte_cap}')
        if key not in byte_lits:
            sym = f'{pfx}_lit_{len(byte_lit_order)}'
            byte_lits[key] = sym
            lit_bytes_by_sym[sym] = key
            byte_lit_order.append((sym, key))
        return byte_lits[key]

    _atom_pack_re = re.compile(r'^(?:[A-Za-z_]\w*(?:\.\w+|->\w+|\[\d+\])*|INT64_C\(-?\d+\)|-?\d+)$')
    _lit_slice_re = re.compile(r'^fsa_slice_make\(([A-Za-z_]\w*),\s*(\d+)U\)$')

    def _parse_rt_pack(s):
        for w, fn in ((1, 'fsa_rt_p8(rt, '), (2, 'fsa_rt_p16(rt, '), (4, 'fsa_rt_p32(rt, ')):
            if s.startswith(fn) and s.endswith(')'):
                inner = s[len(fn):-1].strip()
                depth = 0
                ok = True
                for ch in inner:
                    if ch == '(':
                        depth += 1
                    elif ch == ')':
                        depth -= 1
                        if depth < 0:
                            ok = False
                            break
                if ok and depth == 0:
                    return (w, inner)
        return None

    def _be_byte_exprs(w, expr):
        u = f'((uint64_t)({expr}))'
        if w == 1:
            return [f'(uint8_t)({u} & UINT64_C(0xFF))']
        if w == 2:
            return [
                f'(uint8_t)(({u} >> 8) & UINT64_C(0xFF))',
                f'(uint8_t)({u} & UINT64_C(0xFF))',
            ]
        return [
            f'(uint8_t)(({u} >> 24) & UINT64_C(0xFF))',
            f'(uint8_t)(({u} >> 16) & UINT64_C(0xFF))',
            f'(uint8_t)(({u} >> 8) & UINT64_C(0xFF))',
            f'(uint8_t)({u} & UINT64_C(0xFF))',
        ]

    def _pack_slice_args(strs):
        parsed = []
        for s in strs:
            pk = _parse_rt_pack(s)
            if pk is not None and byte_cap >= pk[0]:
                w, inner = pk
                if _atom_pack_re.match(inner):
                    parsed.append(('pk_atom', w, inner, s))
                else:
                    parsed.append(('pk_expr', w, inner, s))
                continue
            lm = _lit_slice_re.match(s)
            if lm is not None and lm.group(1) in lit_bytes_by_sym and int(lm.group(2)) <= 32:
                parsed.append(('lit', int(lm.group(2)), lit_bytes_by_sym[lm.group(1)], s))
                continue
            parsed.append(('other', 0, None, s))

        out = []
        has_stack_lit = False
        i = 0
        n = len(parsed)
        while i < n:
            kind, w, payload, raw = parsed[i]
            if kind in ('lit', 'pk_atom'):
                run = []
                run_bytes = 0
                has_atom = False
                while i < n and parsed[i][0] in ('lit', 'pk_atom') and run_bytes + parsed[i][1] <= 32:
                    run.append(parsed[i])
                    run_bytes += parsed[i][1]
                    if parsed[i][0] == 'pk_atom':
                        has_atom = True
                    i += 1
                if has_atom and run_bytes > 0:
                    bexprs = []
                    for rkind, rw, rpayload, _ in run:
                        if rkind == 'lit':
                            bexprs.extend(f'UINT8_C({b})' for b in rpayload)
                        else:
                            bexprs.extend(_be_byte_exprs(rw, rpayload))
                    out.append(f'fsa_slice_make((const uint8_t[{run_bytes}]){{ {", ".join(bexprs)} }}, {run_bytes}U)')
                    has_stack_lit = True
                else:
                    for _, _, _, rraw in run:
                        out.append(rraw)
                continue
            if kind == 'pk_expr':
                out.append(f'fsa_pk{w * 8}((uint8_t[{w}]){{0}}, {payload})')
                has_stack_lit = True
                i += 1
                continue
            out.append(raw)
            i += 1
        return out, has_stack_lit

    def _concat_c(strs):
        packed, has_stack = _pack_slice_args(strs)
        if len(packed) == 1:
            if has_stack:
                return f'fsa_rt_catv(rt, (const fsa_slice_t[]){{ {packed[0]} }}, 1U)'
            return packed[0]
        if len(packed) == 2:
            return f'fsa_rt_cat(rt, {packed[0]}, {packed[1]})'
        if len(packed) == 3:
            return f'fsa_rt_cat3(rt, {packed[0]}, {packed[1]}, {packed[2]})'
        if len(packed) == 4:
            return f'fsa_rt_cat4(rt, {packed[0]}, {packed[1]}, {packed[2]}, {packed[3]})'
        return f'fsa_rt_catv(rt, (const fsa_slice_t[]){{ {", ".join(packed)} }}, {len(packed)}U)'

    def _is_error_free_val(node):
        if type(node) in (bool, int, str):
            return True
        if not isinstance(node, dict):
            return False
        if 'seq' in node or 'var' in node or 'event' in node or 'state' in node or 'timer_active' in node:
            return True
        if 'bytes' in node:
            return len(node['bytes']) <= byte_cap
        if 'op' not in node:
            return False
        nop = node['op']
        nargs = node['args']
        if nop in ('bytes_concat', 'bytes_pack8_mod', 'bytes_pack16be_mod', 'bytes_pack32be_mod',
                   'bytes_internet_checksum16', 'bytes_at_or_zero', 'bytes_slice'):
            return False
        if nop == 'bytes_len':
            a0 = nargs[0]
            if isinstance(a0, dict) and ('var' in a0 or 'event' in a0):
                return True
            if isinstance(a0, dict) and 'bytes' in a0:
                return len(a0['bytes']) <= byte_cap
            return False
        if nop in ('add', 'sub', 'mul') and _expr_int_bounds(node) is None:
            return False
        return all(_is_error_free_val(a) for a in nargs)

    def _try_concat_len_parts(concat_node):
        """If every leaf of `concat_node` is error-free, return `(const_sum, dyn_leaves, needs_cap)`."""
        const_sum = 0
        max_sum = 0
        dyn_leaves = []
        for lf in _raw_concat_leaves(concat_node):
            cv = _fold_eval_const(lf, byte_cap)
            if isinstance(cv, tuple):
                const_sum += len(cv)
                max_sum += len(cv)
            elif isinstance(lf, dict) and lf.get('op') in ('bytes_pack8_mod', 'bytes_pack16be_mod', 'bytes_pack32be_mod'):
                pw = {'bytes_pack8_mod': 1, 'bytes_pack16be_mod': 2, 'bytes_pack32be_mod': 4}[lf['op']]
                if byte_cap < pw or not _is_error_free_val(lf['args'][0]):
                    return None
                const_sum += pw
                max_sum += pw
            elif isinstance(lf, dict) and 'var' in lf and lf['var'] in byte_vars:
                bi = byte_vars.index(lf['var'])
                max_sum += bvar_caps[bi]
                dyn_leaves.append(('bvar', bi))
            elif isinstance(lf, dict) and 'event' in lf:
                max_sum += byte_cap
                dyn_leaves.append(('ev', lf))
            elif isinstance(lf, dict) and lf.get('op') == 'bytes_slice':
                sb, soff, sln = lf['args']
                cv_off = _fold_eval_const(soff, byte_cap)
                cv_len = _fold_eval_const(sln, byte_cap)
                if type(cv_off) is not int or cv_off < 0 or type(cv_len) is not int or cv_len < 0:
                    return None
                if isinstance(sb, dict) and 'var' in sb and sb['var'] in byte_vars:
                    bcap_s = bvar_caps[byte_vars.index(sb['var'])]
                elif isinstance(sb, dict) and 'event' in sb:
                    bcap_s = byte_cap
                elif isinstance(sb, dict) and 'bytes' in sb and len(sb['bytes']) <= byte_cap:
                    bcap_s = len(sb['bytes'])
                else:
                    return None
                max_sum += min(cv_len, bcap_s)
                dyn_leaves.append(('ast', lf))
            else:
                return None
        return (const_sum, dyn_leaves, max_sum > byte_cap)

    def exp_builder():
        counts = Counter()
        expr_keys = {}
        ast_sizes = {}
        size_memo = {}
        reps = {}
        shared = {}
        shared_bodies = {}
        planning = True

        def node_size(node):
            nid = id(node)
            if nid in size_memo:
                return size_memo[nid]
            if isinstance(node, dict) and 'args' in node:
                sz = 1 + sum(node_size(a) for a in node['args'])
            else:
                sz = 1
            size_memo[nid] = sz
            return sz

        def raw_concat_leaves(node):
            if isinstance(node, dict) and node.get('op') == 'bytes_concat':
                return raw_concat_leaves(node['args'][0]) + raw_concat_leaves(node['args'][1])
            return [node]

        def is_leaf_expr(node):
            return not (isinstance(node, dict) and 'op' in node)

        def match_u16be_raw(node):
            if not (isinstance(node, dict) and node.get('op') == 'add'):
                return None
            lhs, rhs = node['args']
            if not (isinstance(lhs, dict) and lhs.get('op') == 'mul' and type(lhs['args'][1]) is int and lhs['args'][1] == 256):
                return None
            at0 = lhs['args'][0]
            if not (isinstance(at0, dict) and at0.get('op') == 'bytes_at_or_zero'):
                return None
            if not (isinstance(rhs, dict) and rhs.get('op') == 'bytes_at_or_zero'):
                return None
            buf0, off0 = at0['args']
            buf1, off1 = rhs['args']
            if buf0 != buf1 or not (is_leaf_expr(buf0) or is_leaf_expr(off0)):
                return None
            if type(off0) is int and type(off1) is int and off1 == off0 + 1:
                return (buf0, off0)
            if isinstance(off0, dict) and off1 == {'op': 'add', 'args': [off0, 1]}:
                return (buf0, off0)
            return None

        def match_u32be_raw(node):
            if not (isinstance(node, dict) and node.get('op') == 'add'):
                return None
            lhs, rhs = node['args']
            if not (isinstance(lhs, dict) and lhs.get('op') == 'mul' and type(lhs['args'][1]) is int and lhs['args'][1] == 65536):
                return None
            hi = match_u16be_raw(lhs['args'][0])
            lo = match_u16be_raw(rhs)
            if not hi or not lo or hi[0] != lo[0]:
                return None
            buf0, off0 = hi
            _, off2 = lo
            if type(off0) is int and type(off2) is int and off2 == off0 + 2:
                return (buf0, off0)
            if isinstance(off0, dict) and off2 == {'op': 'add', 'args': [off0, 2]}:
                return (buf0, off0)
            return None

        def _render_concat_len(concat_node, event):
            parts = _try_concat_len_parts(concat_node)
            if parts is None:
                return None
            const_sum, dyn_leaves, needs_cap = parts
            terms = []
            if const_sum or not dyn_leaves:
                terms.append(integer(const_sum))
            for kind, payload in dyn_leaves:
                if kind == 'bvar':
                    terms.append(f'((int64_t)m->blen[{payload}])')
                elif kind == 'ev':
                    terms.append(f'((int64_t)({render_expr(payload, event)}).len)')
                else:
                    terms.append(f'((int64_t)({render_expr(payload, event)}).len)')
            total_c = terms[0] if len(terms) == 1 else '(' + ' + '.join(terms) + ')'
            return f'fsa_rt_len_cap(rt, {total_c})' if needs_cap else total_c

        def concat_leaf_strs(leaves, event):
            # Merge adjacent static byte slices at emit time without mutating AST structure.
            items = []
            for lf in leaves:
                cv = _fold_eval_const(lf, byte_cap)
                if isinstance(cv, tuple):
                    if not cv:
                        continue
                    if items and isinstance(items[-1], tuple) and len(items[-1]) + len(cv) <= byte_cap:
                        items[-1] = items[-1] + cv
                    else:
                        items.append(cv)
                else:
                    items.append(render_expr(lf, event))
            if not items:
                return []
            strs = []
            for it in items:
                if isinstance(it, tuple):
                    sym = intern_byte_lit(it)
                    strs.append('fsa_slice_make(NULL, 0U)' if sym is None else f'fsa_slice_make({sym}, {len(it)}U)')
                else:
                    strs.append(it)
            return strs

        def render_concat_leaves(leaves, event):
            strs = concat_leaf_strs(leaves, event)
            if not strs:
                return 'fsa_slice_make(NULL, 0U)'
            return _concat_c(strs)

        def _csum_strs_c(strs):
            if not strs:
                return 'fsa_rt_csum(rt, fsa_slice_make(NULL, 0U))'
            packed, _ = _pack_slice_args(strs)
            if len(packed) == 1:
                return f'fsa_rt_csum(rt, {packed[0]})'
            return f'fsa_rt_csumv(rt, (const fsa_slice_t[]){{ {", ".join(packed)} }}, {len(packed)}U)'

        def expand(e, event=None):
            if type(e) is bool:
                return '1' if e else '0'
            if type(e) is int:
                return integer(e)
            if type(e) is str:
                return integer(strings.index(e))
            if 'seq' in e:
                return integer(e['seq'])
            if 'bytes' in e:
                sym = intern_byte_lit(e['bytes'])
                if sym is None:
                    return 'fsa_slice_make(NULL, 0U)'
                return f'fsa_slice_make({sym}, {len(e["bytes"])}U)'
            if 'var' in e:
                name = e['var']
                if name in byte_vars:
                    bi = byte_vars.index(name)
                    return f'{pfx}_bvar(m, {bi})'
                return f'm->v[{scalar_vars.index(name)}]'
            if 'event' in e:
                name = e['event']
                spec = model['events'][event]
                fi = list(spec['fields']).index(name)
                if spec['fields'][name] == 'bytes':
                    return f'ev[{fi}].bytes'
                return f'ev[{fi}].i64'
            if 'state' in e:
                return f'(m->state == {states.index(e["state"])})'
            if 'timer_active' in e:
                return f'(m->active[{timers.index(e["timer_active"])}] != 0)'

            cval = _fold_eval_const(e, byte_cap)
            if cval is not None:
                if type(cval) is bool:
                    return '1' if cval else '0'
                if type(cval) is int:
                    return integer(cval)
                if isinstance(cval, tuple):
                    sym = intern_byte_lit(cval)
                    return 'fsa_slice_make(NULL, 0U)' if sym is None else f'fsa_slice_make({sym}, {len(cval)}U)'

            op = e['op']
            if op == 'bytes_concat':
                leaves = _raw_concat_leaves(e)
                non_empty = [
                    lf for lf in leaves
                    if not (isinstance(lf, dict) and 'bytes' in lf and len(lf['bytes']) == 0)
                ]
                if len(non_empty) == 0:
                    return 'fsa_slice_make(NULL, 0U)'
                if len(non_empty) == 1 and isinstance(non_empty[0], dict) and ('var' in non_empty[0] or 'bytes' in non_empty[0]):
                    return render_expr(non_empty[0], event)
                if len(non_empty) >= 2:
                    return render_concat_leaves(non_empty, event)
                return render_concat_leaves(leaves, event)
            if op == 'ite':
                pm = _match_pow2_mod_chain(e)
                if pm is not None:
                    return f'({render_expr(pm[0], event)} & INT64_C({pm[1]}))'
                sg = _match_sub_if_ge(e)
                if sg is not None:
                    return f'fsa_sub_if_ge({render_expr(sg[0], event)}, {integer(sg[1])})'
            if op == 'bytes_len':
                arg0 = e['args'][0]
                if isinstance(arg0, dict) and arg0.get('op') == 'bytes_concat':
                    if planning or expr_keys.get((id(arg0), event)) not in shared:
                        cl = _render_concat_len(arg0, event)
                        if cl is not None:
                            return cl
            if op == 'add':
                m32 = match_u32be_raw(e)
                if m32 is not None:
                    return f'fsa_rt_u32be(rt, {render_expr(m32[0], event)}, {render_expr(m32[1], event)})'
                m16 = match_u16be_raw(e)
                if m16 is not None:
                    return f'fsa_rt_u16be(rt, {render_expr(m16[0], event)}, {render_expr(m16[1], event)})'
            if op in ('add', 'sub', 'mul'):
                c0 = _fold_eval_const(e['args'][0], byte_cap)
                c1 = _fold_eval_const(e['args'][1], byte_cap)
                if op == 'add':
                    if type(c0) is int and c0 == 0:
                        return render_expr(e['args'][1], event)
                    if type(c1) is int and c1 == 0:
                        return render_expr(e['args'][0], event)
                elif op == 'sub':
                    if type(c1) is int and c1 == 0:
                        return render_expr(e['args'][0], event)
                elif op == 'mul':
                    if type(c0) is int and c0 == 1:
                        return render_expr(e['args'][1], event)
                    if type(c1) is int and c1 == 1:
                        return render_expr(e['args'][0], event)
            if op == 'bytes_at_or_zero':
                mpa = _match_pack_at_raw(e, byte_cap)
                if mpa is not None:
                    return _render_pack_at_c(mpa[0], mpa[1], render_expr(mpa[2], event))
            if op == 'bytes_internet_checksum16':
                arg0 = e['args'][0]
                if isinstance(arg0, dict) and arg0.get('op') == 'bytes_concat':
                    if planning or expr_keys.get((id(arg0), event)) not in shared:
                        return _csum_strs_c(concat_leaf_strs(_raw_concat_leaves(arg0), event))
            args = [render_expr(x, event) for x in e['args']]
            if op in ('eq', 'ne') and infer(e['args'][0], model, event) == 'bytes':
                fn = f'fsa_slice_eq({args[0]}, {args[1]})'
                return fn if op == 'eq' else f'(!{fn})'
            if op == 'bytes_len':
                return f'((int64_t)({args[0]}).len)'
            if op == 'bytes_concat':
                return f'fsa_rt_cat(rt, {args[0]}, {args[1]})'
            if op == 'bytes_slice':
                return f'fsa_rt_slice(rt, {args[0]}, {args[1]}, {args[2]})'
            if op == 'bytes_at_or_zero':
                return f'fsa_rt_at(rt, {args[0]}, {args[1]})'
            if op == 'bytes_pack8_mod':
                return f'fsa_rt_p8(rt, {args[0]})'
            if op == 'bytes_pack16be_mod':
                return f'fsa_rt_p16(rt, {args[0]})'
            if op == 'bytes_pack32be_mod':
                return f'fsa_rt_p32(rt, {args[0]})'
            if op == 'bytes_internet_checksum16':
                return f'fsa_rt_csum(rt, {args[0]})'
            binary = {'eq': '==', 'ne': '!=', 'le': '<=', 'ge': '>=', 'and': '&&', 'or': '||'}
            if op in binary:
                return f'({args[0]} {binary[op]} {args[1]})'
            if op == 'not':
                return f'(!{args[0]})'
            if op == 'implies':
                return f'(!{args[0]} || {args[1]})'
            if op == 'ite':
                return f'({args[0]} ? {args[1]} : {args[2]})'
            if op == 'seq_lt':
                return f'fsa_seq_lt({args[0]}, {args[1]})'
            if op == 'seq_le':
                return f'fsa_seq_le({args[0]}, {args[1]})'
            if op == 'seq_comparable':
                return f'fsa_seq_comparable({args[0]}, {args[1]})'
            if op == 'seq_add':
                return f'fsa_seq_add({args[0]}, {args[1]})'
            if op == 'seq_distance':
                return f'fsa_seq_dist({args[0]}, {args[1]})'
            if op == 'min':
                return f'fsa_min({args[0]}, {args[1]})'
            if _expr_int_bounds(e) is not None:
                op_ch = {'add': '+', 'sub': '-', 'mul': '*'}[op]
                return f'({args[0]} {op_ch} {args[1]})'
            if cert_var_bounds and _expr_int_bounds(e, cert_var_bounds) is not None:
                _record_cert_elision(op, e, event)
                return {'add': 'fsa_rt_add_cert', 'sub': 'fsa_rt_sub_cert', 'mul': 'fsa_rt_mul_cert'}[op] + f'(rt, {args[0]}, {args[1]})'
            return {'add': 'fsa_rt_add', 'sub': 'fsa_rt_sub', 'mul': 'fsa_rt_mul'}[op] + f'(rt, {args[0]}, {args[1]})'

        def render_expr(e, event=None):
            compound = isinstance(e, dict) and 'op' in e
            if not planning and compound:
                key = expr_keys.get((id(e), event))
                if key in shared:
                    return f'{shared[key]}(m, ev, rt)'
            rendered = expand(e, event)
            if planning and compound:
                kind = 'fsa_slice_t' if infer(e, model, event) == 'bytes' else 'int64_t'
                key = (kind, rendered)
                expr_keys[(id(e), event)] = key
                counts[key] += 1
                ast_sizes.setdefault(key, node_size(e))
                reps.setdefault(key, (e, event))
            return rendered

        for r in model['transitions']:
            ev = r['event']
            render_expr(r['guard'], ev)
            for act in r['actions']:
                k, p = next(iter(act.items()))
                if k in ('set', 'let'):
                    render_expr(p['value'], ev)
                elif k in ('emit', 'emit_if'):
                    for val_e in p['fields'].values():
                        render_expr(val_e, ev)
                elif k in ('arm', 'arm_if'):
                    render_expr(p['delay_ms'], ev)
                if k in ('emit_if', 'arm_if', 'cancel_if'):
                    render_expr(p['when'], ev)
        for inv in model['invariants']:
            render_expr(inv['assert'], None)

        min_expr_len = 48
        planning = False
        candidates = sorted((k for k, n in counts.items() if n >= 2),
                            key=lambda k: (ast_sizes[k], k))
        for k in candidates:
            e, ev = reps[k]
            if ast_sizes[k] < 3:
                continue
            body_after_sub = expand(e, ev)
            if len(body_after_sub) >= min_expr_len or (counts[k] >= 3 and len(body_after_sub) >= 32):
                shared[k] = f'{pfx}_expr_{len(shared)}'
                shared_bodies[k] = body_after_sub

        def ast_helper_for(e, event):
            if not (isinstance(e, dict) and 'op' in e):
                return None
            return shared.get(expr_keys.get((id(e), event)))

        return render_expr, shared, shared_bodies, ast_helper_for, reps

    exp, shared_helpers, shared_bodies, ast_to_helper, shared_reps = exp_builder()

    # Anti-unification template outliner for large strict expression skeletons (e.g. packet framing)
    def build_templates():
        def is_leaf_t(node):
            return not (isinstance(node, dict) and 'op' in node)

        def match_u16_t(node):
            if not (isinstance(node, dict) and node.get('op') == 'add'):
                return None
            lhs, rhs = node['args']
            if not (isinstance(lhs, dict) and lhs.get('op') == 'mul' and type(lhs['args'][1]) is int and lhs['args'][1] == 256):
                return None
            at0 = lhs['args'][0]
            if not (isinstance(at0, dict) and at0.get('op') == 'bytes_at_or_zero'):
                return None
            if not (isinstance(rhs, dict) and rhs.get('op') == 'bytes_at_or_zero'):
                return None
            b0, o0 = at0['args']
            b1, o1 = rhs['args']
            if b0 != b1 or not (is_leaf_t(b0) or is_leaf_t(o0)):
                return None
            if type(o0) is int and type(o1) is int and o1 == o0 + 1:
                return (b0, o0)
            if isinstance(o0, dict) and o1 == {'op': 'add', 'args': [o0, 1]}:
                return (b0, o0)
            return None

        def match_u32_t(node):
            if not (isinstance(node, dict) and node.get('op') == 'add'):
                return None
            lhs, rhs = node['args']
            if not (isinstance(lhs, dict) and lhs.get('op') == 'mul' and type(lhs['args'][1]) is int and lhs['args'][1] == 65536):
                return None
            hi = match_u16_t(lhs['args'][0])
            lo = match_u16_t(rhs)
            if not hi or not lo or hi[0] != lo[0]:
                return None
            b0, o0 = hi
            _, o2 = lo
            if type(o0) is int and type(o2) is int and o2 == o0 + 2:
                return (b0, o0)
            if isinstance(o0, dict) and o2 == {'op': 'add', 'args': [o0, 2]}:
                return (b0, o0)
            return None

        def render_concat_strs(strs):
            return _concat_c(strs)

        def apply_strict_op(op_tag, args_c):
            if op_tag == 'concat_n':
                return render_concat_strs(args_c)
            if op_tag == 'u32be':
                return f'fsa_rt_u32be(rt, {args_c[0]}, {args_c[1]})'
            if op_tag == 'u16be':
                return f'fsa_rt_u16be(rt, {args_c[0]}, {args_c[1]})'
            if op_tag == 'bytes_eq':
                return f'fsa_slice_eq({args_c[0]}, {args_c[1]})'
            if op_tag == 'bytes_ne':
                return f'(!fsa_slice_eq({args_c[0]}, {args_c[1]}))'
            if op_tag == 'bytes_len':
                return f'((int64_t)({args_c[0]}).len)'
            if op_tag == 'len_cap':
                return f'fsa_rt_len_cap(rt, {args_c[0]})'
            if op_tag == 'bytes_slice':
                return f'fsa_rt_slice(rt, {args_c[0]}, {args_c[1]}, {args_c[2]})'
            if op_tag.startswith('pack_at_'):
                _, _, w_s, k_s = op_tag.split('_')
                return _render_pack_at_c(int(w_s), int(k_s), args_c[0])
            if op_tag.startswith('bitand_'):
                mask = int(op_tag.split('_', 1)[1])
                return f'({args_c[0]} & INT64_C({mask}))'
            if op_tag.startswith('sub_if_ge_'):
                cval = int(op_tag.split('_', 3)[3])
                return f'fsa_sub_if_ge({args_c[0]}, {integer(cval)})'
            if op_tag == 'bytes_at_or_zero':
                return f'fsa_rt_at(rt, {args_c[0]}, {args_c[1]})'
            if op_tag == 'bytes_pack8_mod':
                return f'fsa_rt_p8(rt, {args_c[0]})'
            if op_tag == 'bytes_pack16be_mod':
                return f'fsa_rt_p16(rt, {args_c[0]})'
            if op_tag == 'bytes_pack32be_mod':
                return f'fsa_rt_p32(rt, {args_c[0]})'
            if op_tag == 'bytes_internet_checksum16':
                return f'fsa_rt_csum(rt, {args_c[0]})'
            if op_tag == 'csum_n':
                packed, _ = _pack_slice_args(args_c)
                if len(packed) == 1:
                    return f'fsa_rt_csum(rt, {packed[0]})'
                return f'fsa_rt_csumv(rt, (const fsa_slice_t[]){{ {", ".join(packed)} }}, {len(packed)}U)'
            binary = {'eq': '==', 'ne': '!=', 'le': '<=', 'ge': '>=', 'and': '&&', 'or': '||'}
            if op_tag in binary:
                return f'({args_c[0]} {binary[op_tag]} {args_c[1]})'
            if op_tag == 'implies':
                return f'(!{args_c[0]} || {args_c[1]})'
            if op_tag == 'ite':
                return f'({args_c[0]} ? {args_c[1]} : {args_c[2]})'
            if op_tag == 'not':
                return f'(!{args_c[0]})'
            if op_tag == 'seq_lt':
                return f'fsa_seq_lt({args_c[0]}, {args_c[1]})'
            if op_tag == 'seq_le':
                return f'fsa_seq_le({args_c[0]}, {args_c[1]})'
            if op_tag == 'seq_comparable':
                return f'fsa_seq_comparable({args_c[0]}, {args_c[1]})'
            if op_tag == 'seq_add':
                return f'fsa_seq_add({args_c[0]}, {args_c[1]})'
            if op_tag == 'seq_distance':
                return f'fsa_seq_dist({args_c[0]}, {args_c[1]})'
            if op_tag == 'min':
                return f'fsa_min({args_c[0]}, {args_c[1]})'
            if op_tag in ('add_nf', 'sub_nf', 'mul_nf'):
                op_ch = {'add_nf': '+', 'sub_nf': '-', 'mul_nf': '*'}[op_tag]
                return f'({args_c[0]} {op_ch} {args_c[1]})'
            if op_tag in ('add_cert', 'sub_cert', 'mul_cert'):
                fn = {'add_cert': 'fsa_rt_add_cert', 'sub_cert': 'fsa_rt_sub_cert', 'mul_cert': 'fsa_rt_mul_cert'}[op_tag]
                return f'{fn}(rt, {args_c[0]}, {args_c[1]})'
            return {'add': 'fsa_rt_add', 'sub': 'fsa_rt_sub', 'mul': 'fsa_rt_mul'}[op_tag] + f'(rt, {args_c[0]}, {args_c[1]})'

        def plain_leaf_c(e, event):
            if type(e) is bool:
                return '1' if e else '0'
            if type(e) is int:
                return integer(e)
            if type(e) is str:
                return integer(strings.index(e))
            if 'seq' in e:
                return integer(e['seq'])
            if 'bytes' in e:
                sym = intern_byte_lit(e['bytes'])
                return 'fsa_slice_make(NULL, 0U)' if sym is None else f'fsa_slice_make({sym}, {len(e["bytes"])}U)'
            if 'var' in e:
                name = e['var']
                if name in byte_vars:
                    bi = byte_vars.index(name)
                    return f'{pfx}_bvar(m, {bi})'
                return f'm->v[{scalar_vars.index(name)}]'
            if 'event' in e:
                name = e['event']
                spec = model['events'][event]
                fi = list(spec['fields']).index(name)
                return f'ev[{fi}].bytes' if spec['fields'][name] == 'bytes' else f'ev[{fi}].i64'
            if 'state' in e:
                return f'(m->state == {states.index(e["state"])})'
            if 'timer_active' in e:
                return f'(m->active[{timers.index(e["timer_active"])}] != 0)'
            raise AssertionError(f'Unexpected leaf: {e}')

        # CTree tuple: (ctype, op_tag, children_tuple, exact_c, node_count, ast_node, event)
        def build_ctree(e, event):
            if not (isinstance(e, dict) and 'op' in e):
                ctype = 'fsa_slice_t' if infer(e, model, event) == 'bytes' else 'int64_t'
                return (ctype, 'leaf', (), plain_leaf_c(e, event), 1, e, event)
            cval = _fold_eval_const(e, byte_cap)
            if type(cval) is bool:
                return ('int64_t', 'leaf', (), '1' if cval else '0', 1, e, event)
            if type(cval) is int:
                return ('int64_t', 'leaf', (), integer(cval), 1, e, event)
            op = e['op']
            if op == 'bytes_concat':
                leaves = _raw_concat_leaves(e)
                ch = tuple(build_ctree(lf, event) for lf in leaves)
                ec = apply_strict_op('concat_n', [x[3] for x in ch])
                return ('fsa_slice_t', 'concat_n', ch, ec, 1 + sum(x[4] for x in ch), e, event)
            if op == 'ite':
                pm = _match_pow2_mod_chain(e)
                if pm is not None:
                    tag = f'bitand_{pm[1]}'
                    ch = (build_ctree(pm[0], event),)
                    return ('int64_t', tag, ch, apply_strict_op(tag, [ch[0][3]]), 1 + ch[0][4], e, event)
                sg = _match_sub_if_ge(e)
                if sg is not None:
                    tag = f'sub_if_ge_{sg[1]}'
                    ch = (build_ctree(sg[0], event),)
                    return ('int64_t', tag, ch, apply_strict_op(tag, [ch[0][3]]), 1 + ch[0][4], e, event)
            if op == 'bytes_len' and isinstance(e['args'][0], dict) and e['args'][0].get('op') == 'bytes_concat':
                arg0 = e['args'][0]
                if ast_to_helper(arg0, event) is None:
                    parts = _try_concat_len_parts(arg0)
                    if parts is not None:
                        const_sum, dyn_leaves, needs_cap = parts
                        term_nodes = []
                        if const_sum or not dyn_leaves:
                            term_nodes.append(('int64_t', 'leaf', (), integer(const_sum), 1, None, event))
                        for kind, payload in dyn_leaves:
                            if kind == 'bvar':
                                term_nodes.append(('int64_t', 'leaf', (), f'((int64_t)m->blen[{payload}])', 1, None, event))
                            else:
                                sc = build_ctree(payload, event)
                                term_nodes.append(('int64_t', 'bytes_len', (sc,), apply_strict_op('bytes_len', [sc[3]]), 1 + sc[4], None, event))
                        cur = term_nodes[0]
                        for tn in term_nodes[1:]:
                            cur = ('int64_t', 'add_nf', (cur, tn), apply_strict_op('add_nf', [cur[3], tn[3]]), 1 + cur[4] + tn[4], None, event)
                        if needs_cap:
                            cur = ('int64_t', 'len_cap', (cur,), apply_strict_op('len_cap', [cur[3]]), 1 + cur[4], None, event)
                        return (cur[0], cur[1], cur[2], cur[3], cur[4], e, event)
            if op == 'add':
                m32 = match_u32_t(e)
                if m32 is not None:
                    ch = (build_ctree(m32[0], event), build_ctree(m32[1], event))
                    return ('int64_t', 'u32be', ch, apply_strict_op('u32be', [ch[0][3], ch[1][3]]), 1 + ch[0][4] + ch[1][4], e, event)
                m16 = match_u16_t(e)
                if m16 is not None:
                    ch = (build_ctree(m16[0], event), build_ctree(m16[1], event))
                    return ('int64_t', 'u16be', ch, apply_strict_op('u16be', [ch[0][3], ch[1][3]]), 1 + ch[0][4] + ch[1][4], e, event)
            if op in ('add', 'sub', 'mul'):
                c0 = _fold_eval_const(e['args'][0], byte_cap)
                c1 = _fold_eval_const(e['args'][1], byte_cap)
                if op == 'add':
                    if type(c0) is int and c0 == 0:
                        return build_ctree(e['args'][1], event)
                    if type(c1) is int and c1 == 0:
                        return build_ctree(e['args'][0], event)
                elif op == 'sub':
                    if type(c1) is int and c1 == 0:
                        return build_ctree(e['args'][0], event)
                elif op == 'mul':
                    if type(c0) is int and c0 == 1:
                        return build_ctree(e['args'][1], event)
                    if type(c1) is int and c1 == 1:
                        return build_ctree(e['args'][0], event)
            if op == 'bytes_at_or_zero':
                mpa = _match_pack_at_raw(e, byte_cap)
                if mpa is not None:
                    tag = f'pack_at_{mpa[0]}_{mpa[1]}'
                    ch = (build_ctree(mpa[2], event),)
                    return ('int64_t', tag, ch, apply_strict_op(tag, [ch[0][3]]), 1 + ch[0][4], e, event)
            if op == 'bytes_internet_checksum16':
                cnode = build_ctree(e['args'][0], event)
                if cnode[1] == 'concat_n' and ast_to_helper(e['args'][0], event) is None:
                    ch = cnode[2]
                    ec = apply_strict_op('csum_n', [x[3] for x in ch])
                    return ('int64_t', 'csum_n', ch, ec, 1 + sum(x[4] for x in ch), e, event)
                ch = (cnode,)
                ec = apply_strict_op(op, [cnode[3]])
                ctype = 'fsa_slice_t' if infer(e, model, event) == 'bytes' else 'int64_t'
                return (ctype, op, ch, ec, 1 + cnode[4], e, event)
            ch = tuple(build_ctree(a, event) for a in e['args'])
            op_tag = op
            if op in ('eq', 'ne') and ch[0][0] == 'fsa_slice_t':
                op_tag = 'bytes_eq' if op == 'eq' else 'bytes_ne'
            elif op in ('add', 'sub', 'mul') and _expr_int_bounds(e) is not None:
                op_tag = f'{op}_nf'
            elif op in ('add', 'sub', 'mul') and cert_var_bounds and _expr_int_bounds(e, cert_var_bounds) is not None:
                _record_cert_elision(op, e, event)
                op_tag = f'{op}_cert'
            ctype = 'fsa_slice_t' if infer(e, model, event) == 'bytes' else 'int64_t'
            ec = apply_strict_op(op_tag, [x[3] for x in ch])
            return (ctype, op_tag, ch, ec, 1 + sum(x[4] for x in ch), e, event)

        def make_tail_node(children_slice, ev):
            if len(children_slice) == 1:
                return children_slice[0]
            ec = apply_strict_op('concat_n', [x[3] for x in children_slice])
            return ('fsa_slice_t', 'concat_n', children_slice, ec, 1 + sum(x[4] for x in children_slice), None, ev)

        def ctree_to_ttree(ct, skip_root=False):
            # TTree: (ctype, op_tag, children_tuple, c_str, depth)
            if not skip_root and ct[5] is not None:
                hname = ast_to_helper(ct[5], ct[6])
                if hname is not None:
                    return (ct[0], 'leaf', (), f'{hname}(m, ev, rt)', 1)
            if ct[1] == 'leaf' or not ct[2]:
                return (ct[0], 'leaf', (), ct[3], 1)
            ch = tuple(ctree_to_ttree(x, False) for x in ct[2])
            ec_s = apply_strict_op(ct[1], [x[3] for x in ch]) if not ct[1].startswith('emit:') else ct[3]
            return (ct[0], ct[1], ch, ec_s, 1 + max(x[4] for x in ch))

        def cse_ttree_roots(roots):
            total_cnt = Counter()
            strict_set = set()
            info = {}

            def visit(tt, is_strict):
                c_s = tt[3]
                is_hoistable_leaf = (tt[1] == 'leaf' and c_s.endswith('(m, ev, rt)'))
                if (tt[1] != 'leaf' and tt[2]) or is_hoistable_leaf:
                    total_cnt[c_s] += 1
                    if is_strict:
                        strict_set.add(c_s)
                    if c_s not in info:
                        info[c_s] = tt
                    op_t = tt[1]
                    for ci, child in enumerate(tt[2]):
                        ch_strict = is_strict and (op_t not in ('and', 'or', 'implies', 'ite') or ci == 0)
                        visit(child, ch_strict)

            for rt in roots:
                visit(rt, True)

            chosen = sorted(
                (
                    cs for cs in strict_set
                    if total_cnt[cs] >= 2 and (len(cs) >= 28 or (info[cs][1] == 'leaf' and len(cs) >= 14))
                ),
                key=lambda cs: (info[cs][4], len(cs), cs),
            )
            if not chosen:
                return [], [rt[3] for rt in roots]

            sub_map = {}

            def render_sub(tt):
                if tt[3] in sub_map:
                    return sub_map[tt[3]]
                if tt[1] == 'leaf' or not tt[2]:
                    return tt[3]
                return apply_strict_op(tt[1], [render_sub(x) for x in tt[2]])

            cse_decls = []
            for cs in chosen:
                tt = info[cs]
                if tt[1] == 'leaf' or not tt[2]:
                    body_sub = tt[3]
                    min_sub = 14
                else:
                    body_sub = apply_strict_op(tt[1], [render_sub(x) for x in tt[2]])
                    min_sub = 24
                if len(body_sub) < min_sub:
                    continue
                vname = f'_tcse_{len(cse_decls)}'
                cse_decls.append(f'    {tt[0]} {vname} = {body_sub};')
                sub_map[cs] = vname
            return cse_decls, [render_sub(rt) for rt in roots]

        def lgg_group(trees):
            param_map = {}
            param_specs = []
            param_keys = []

            def rollback_to(n_saved):
                while len(param_specs) > n_saved:
                    param_specs.pop()
                    k_rem = param_keys.pop()
                    del param_map[k_rem]

            def walk(grp, is_root=False):
                # Returns (TTree, fixed_nodes)
                c0 = grp[0][0]
                op0 = grp[0][1]
                if not is_root and not op0.startswith('emit:') and len({g[3] for g in grp}) == 1:
                    return ctree_to_ttree(grp[0], False), grp[0][4]
                if op0.startswith('emit:') and all(g[1] == op0 for g in grp):
                    m = len(grp[0][2])
                    res = [walk([g[2][i] for g in grp]) for i in range(m)]
                    ch_t = tuple(r[0] for r in res)
                    return ('void', op0, ch_t, '||EMIT_SEP||'.join(x[3] for x in ch_t), 1 + max((x[4] for x in ch_t), default=0)), 2 + sum(r[1] for r in res)
                if op0 in ('and', 'or', 'implies') and all(g[1] == op0 for g in grp):
                    snap = len(param_specs)
                    r0 = walk([g[2][0] for g in grp])
                    after_lhs = len(param_specs)
                    r1 = walk([g[2][1] for g in grp])
                    if len(param_specs) == after_lhs:
                        ch_t = (r0[0], r1[0])
                        ec = apply_strict_op(op0, [r0[0][3], r1[0][3]])
                        return (c0, op0, ch_t, ec, 1 + max(r0[0][4], r1[0][4])), 1 + r0[1] + r1[1]
                    rollback_to(snap)
                elif op0 == 'ite' and all(g[1] == 'ite' for g in grp):
                    snap = len(param_specs)
                    r0 = walk([g[2][0] for g in grp])
                    after_cond = len(param_specs)
                    r1 = walk([g[2][1] for g in grp])
                    r2 = walk([g[2][2] for g in grp])
                    if len(param_specs) == after_cond:
                        ch_t = (r0[0], r1[0], r2[0])
                        ec = apply_strict_op('ite', [r0[0][3], r1[0][3], r2[0][3]])
                        return (c0, 'ite', ch_t, ec, 1 + max(r0[0][4], r1[0][4], r2[0][4])), 1 + r0[1] + r1[1] + r2[1]
                    rollback_to(snap)
                elif op0 in ('concat_n', 'csum_n') and all(g[1] == op0 for g in grp):
                    lens = {len(g[2]) for g in grp}
                    if len(lens) == 1:
                        m = next(iter(lens))
                        res = [walk([g[2][i] for g in grp]) for i in range(m)]
                        ch_t = tuple(r[0] for r in res)
                        ec = apply_strict_op(op0, [x[3] for x in ch_t])
                        return (c0, op0, ch_t, ec, 1 + max(x[4] for x in ch_t)), 1 + sum(r[1] for r in res)
                    m_min = min(lens)
                    if m_min >= 5:
                        res = [walk([g[2][i] for g in grp]) for i in range(m_min - 1)]
                        tails = [make_tail_node(g[2][m_min - 1:], g[6]) for g in grp]
                        tres = walk(tails)
                        res.append(tres)
                        ch_t = tuple(r[0] for r in res)
                        ec = apply_strict_op(op0, [x[3] for x in ch_t])
                        return (c0, op0, ch_t, ec, 1 + max(x[4] for x in ch_t)), 1 + sum(r[1] for r in res)
                elif op0 not in ('leaf', 'and', 'or', 'implies', 'ite') and all(g[1] == op0 and len(g[2]) == len(grp[0][2]) for g in grp):
                    m = len(grp[0][2])
                    res = [walk([g[2][i] for g in grp]) for i in range(m)]
                    ch_t = tuple(r[0] for r in res)
                    ec = apply_strict_op(op0, [x[3] for x in ch_t])
                    return (c0, op0, ch_t, ec, 1 + max(x[4] for x in ch_t)), 1 + sum(r[1] for r in res)
                sig = (c0, tuple(g[3] for g in grp))
                if sig not in param_map:
                    pid = len(param_specs)
                    param_map[sig] = pid
                    param_specs.append((c0, list(grp)))
                    param_keys.append(sig)
                else:
                    pid = param_map[sig]
                return (c0, 'leaf', (), f'_p{pid}', 1), 0

            body_tt, fixed_nodes = walk(trees, is_root=True)
            return body_tt, fixed_nodes, param_specs

        # 1. Cluster whole emit actions first
        emit_occ = []
        for r in model['transitions']:
            ev = r['event']
            for act in r['actions']:
                k, p = next(iter(act.items()))
                if k in ('emit', 'emit_if'):
                    msg_name = p['message']
                    mfields = model['messages'][msg_name]['fields']
                    if not mfields or 'string' in mfields.values():
                        continue
                    mid = messages.index(msg_name)
                    ch = tuple(build_ctree(p['fields'][fn], ev) for fn in mfields)
                    tot_n = 2 + sum(x[4] for x in ch)
                    if tot_n >= 8:
                        ec = f'EMIT_{mid}(' + ', '.join(x[3] for x in ch) + ')'
                        emit_occ.append(((id(act), ev), ('void', f'emit:{mid}', ch, ec, tot_n, p, ev)))

        emit_occ.sort(key=lambda item: (-item[1][4], item[1][3]))
        used_eidx = set()
        covered_val_keys = set()
        etmpl_defs = []
        etmpl_calls = {}
        for i, (okey_i, tr_i) in enumerate(emit_occ):
            if i in used_eidx:
                continue
            compat = []
            for j in range(i + 1, len(emit_occ)):
                if j in used_eidx or emit_occ[j][1][1] != tr_i[1]:
                    continue
                _, fnodes, pspecs = lgg_group([tr_i, emit_occ[j][1]])
                if fnodes >= 6 and len(pspecs) <= 12:
                    compat.append((fnodes, -len(pspecs), j))
            if not compat:
                continue
            compat.sort(reverse=True)
            cluster_indices = [i]
            cur_tt, cur_pspecs = None, None
            for _, _, j in compat:
                cand_trees = [emit_occ[idx][1] for idx in cluster_indices + [j]]
                b_tt, fnodes, pspecs = lgg_group(cand_trees)
                if fnodes >= 6 and len(pspecs) <= 12:
                    cluster_indices.append(j)
                    cur_tt, cur_pspecs = b_tt, pspecs
            if len(cluster_indices) < 2 or cur_tt is None:
                continue
            if (len(cluster_indices) - 1) * len(cur_tt[3]) < 120:
                continue
            etname = f'{pfx}_etmpl_{len(etmpl_defs)}'
            mid = int(tr_i[1].split(':', 1)[1])
            param_types = [ps[0] for ps in cur_pspecs]
            cse_decls, f_strs = cse_ttree_roots(list(cur_tt[2]))
            etmpl_defs.append((etname, mid, param_types, cse_decls, f_strs))
            for pos_k, idx in enumerate(cluster_indices):
                used_eidx.add(idx)
                ok_k = emit_occ[idx][0]
                p_dict = emit_occ[idx][1][5]
                ev_k = emit_occ[idx][1][6]
                for val_e in p_dict['fields'].values():
                    covered_val_keys.add((id(val_e), ev_k))
                arg_nodes = [ps[1][pos_k] for ps in cur_pspecs]
                etmpl_calls[ok_k] = (etname, param_types, arg_nodes)

        # 2. Cluster remaining standalone set/emit expressions (keeping Step 2 focused on large RHSs)
        occ = []
        for r in model['transitions']:
            ev = r['event']
            for act in r['actions']:
                k, p = next(iter(act.items()))
                if k == 'set':
                    tr = build_ctree(p['value'], ev)
                    if tr[4] >= 14:
                        occ.append(((id(p['value']), ev), tr))
                elif k in ('emit', 'emit_if'):
                    for val_e in p['fields'].values():
                        if (id(val_e), ev) in covered_val_keys:
                            continue
                        tr = build_ctree(val_e, ev)
                        if tr[4] >= 14:
                            occ.append(((id(val_e), ev), tr))

        seen_occ = set()
        by_exact = defaultdict(list)
        for okey, tr in occ:
            if okey not in seen_occ:
                seen_occ.add(okey)
                by_exact[tr[3]].append((okey, tr))
        uniq_occ = [(lst[0][0], lst[0][1]) for lst in by_exact.values()]
        uniq_occ.sort(key=lambda item: (-item[1][4], item[1][3]))

        used_idx = set()
        tmpl_defs = []
        tmpl_calls = {}
        for i, (okey_i, tr_i) in enumerate(uniq_occ):
            if i in used_idx:
                continue
            compat = []
            for j in range(i + 1, len(uniq_occ)):
                if j in used_idx or uniq_occ[j][1][0] != tr_i[0]:
                    continue
                _, fnodes, pspecs = lgg_group([tr_i, uniq_occ[j][1]])
                if fnodes >= 10 and 1 <= len(pspecs) <= 12:
                    compat.append((fnodes, -len(pspecs), j))
            if not compat:
                continue
            compat.sort(reverse=True)
            cluster_indices = [i]
            cur_tt, cur_pspecs = None, None
            for _, _, j in compat:
                cand_trees = [uniq_occ[idx][1] for idx in cluster_indices + [j]]
                b_tt, fnodes, pspecs = lgg_group(cand_trees)
                if fnodes >= 10 and 1 <= len(pspecs) <= 12:
                    cluster_indices.append(j)
                    cur_tt, cur_pspecs = b_tt, pspecs
            if len(cluster_indices) < 2 or cur_tt is None:
                continue
            tot_occ = sum(len(by_exact[uniq_occ[idx][1][3]]) for idx in cluster_indices)
            if (tot_occ - 1) * len(cur_tt[3]) < 180:
                continue
            tname = f'{pfx}_tmpl_{len(tmpl_defs)}'
            param_types = [ps[0] for ps in cur_pspecs]
            cse_decls, b_strs = cse_ttree_roots([cur_tt])
            tmpl_defs.append((tname, tr_i[0], param_types, cse_decls, b_strs[0]))
            for pos_k, idx in enumerate(cluster_indices):
                used_idx.add(idx)
                arg_nodes = [ps[1][pos_k] for ps in cur_pspecs]
                for ok_k, _ in by_exact[uniq_occ[idx][1][3]]:
                    tmpl_calls[ok_k] = (tname, param_types, arg_nodes)

        def cse_expr_body(e_expr, ev_expr):
            tt = ctree_to_ttree(build_ctree(e_expr, ev_expr), skip_root=True)
            cdecls, rstrs = cse_ttree_roots([tt])
            return cdecls, rstrs[0]

        return tmpl_defs, tmpl_calls, etmpl_defs, etmpl_calls, cse_expr_body

    tmpl_defs, tmpl_calls, etmpl_defs, etmpl_calls, cse_expr_body = build_templates()

    def render_tmpl_arg(arg_ct):
        if arg_ct[5] is not None:
            return exp(arg_ct[5], arg_ct[6])
        if arg_ct[1] == 'concat_n' and arg_ct[2]:
            return _concat_c([render_tmpl_arg(c) for c in arg_ct[2]])
        return arg_ct[3]

    # Build header
    h = [
        f'/* Generated by Formal-Spec-Agent ({BACKEND_NAME}) — do not edit manually. */',
        f'#ifndef {PFX}_H',
        f'#define {PFX}_H',
        '',
    ]
    if config_header:
        h.append(f'#include "{config_header}"')
        h.append('')
    if shared_runtime:
        h.extend([
            '#ifndef FSA_RUNTIME_SHARED',
            '#define FSA_RUNTIME_SHARED 1',
            '#endif',
            '#ifndef FSA_SYSTEM_MODULE',
            '#define FSA_SYSTEM_MODULE 1',
            '#endif',
        ])
    h.extend([
        '#include "fsa_lib_runtime.h"',
        '',
        f'#ifndef {PFX}_BYTE_CAP',
        f'#define {PFX}_BYTE_CAP {byte_cap}U',
        '#endif',
        f'#ifndef {PFX}_STEP_SCRATCH_BYTES',
        f'#define {PFX}_STEP_SCRATCH_BYTES {arena_cap}U',
        '#endif',
        f'#define {PFX}_NUM_STATES {len(states)}',
        f'#define {PFX}_NUM_SCALAR_VARS {nsv}',
        f'#define {PFX}_NUM_BYTE_VARS {nb}',
        f'#define {PFX}_NUM_EVENTS {len(events)}',
        f'#define {PFX}_NUM_TIMERS {nt}',
        f'#define {PFX}_NUM_MESSAGES {len(messages)}',
        f'#define {PFX}_NUM_STRINGS {len(strings)}',
        f'#define {PFX}_NUM_RULES {len(model["transitions"])}',
        '',
        f'#ifndef {PFX}_CHECK_CONFLICTS',
        f'#ifdef FSA_STRICT',
        f'#define {PFX}_CHECK_CONFLICTS 1',
        f'#else',
        f'#define {PFX}_CHECK_CONFLICTS {0 if fast_dispatch else 1}',
        f'#endif',
        '#endif',
        f'#ifndef {PFX}_ATOMIC_ROLLBACK',
        f'#ifdef FSA_STRICT',
        f'#define {PFX}_ATOMIC_ROLLBACK 1',
        f'#else',
        f'#define {PFX}_ATOMIC_ROLLBACK {0 if fast_dispatch else 1}',
        f'#endif',
        '#endif',
        f'#ifndef {PFX}_CHECK_INVARIANTS',
        f'#ifdef FSA_STRICT',
        f'#define {PFX}_CHECK_INVARIANTS 1',
        f'#else',
        f'#define {PFX}_CHECK_INVARIANTS {0 if fast_dispatch else 1}',
        f'#endif',
        '#endif',
        f'#define {PFX}_HAS_TEXT_EVENTS {1 if has_text else 0}',
        '',
    ])

    if has_text:
        h.extend([
            f'#define {PFX}_TEXT_CAP {TEXT_CAP}',
            f'#define {PFX}_TEXT_POOL_CAP {TEXT_POOL_CAP}',
            'typedef struct {',
            '    int count;',
            f'    uint16_t len[{PFX}_TEXT_POOL_CAP];',
            f'    char data[{PFX}_TEXT_POOL_CAP][{PFX}_TEXT_CAP];',
            f'}} {pfx}_text_pool_t;',
            '',
        ])

    for title, pairs in (
        ('States', state_enums),
        ('Events', ev_enums),
        ('Messages', msg_enums),
        ('Timers', timer_enums),
        ('Scalar variables', svar_enums),
        ('Byte variables', bvar_enums),
        ('Static string literals', str_enums),
    ):
        if pairs:
            h.append(f'/* {title} */')
            h.append('enum {')
            for _, idx, sym in pairs:
                h.append(f'    {sym} = {idx},')
            h.append('};')
            h.append('')

    if nb > 0 and packed_bpool:
        for bi, bcp in enumerate(bvar_caps):
            cmac = _bvar_cap_macro(bi)
            h.append(f'#ifndef {cmac}')
            h.append(f'#define {cmac} {bcp}U')
            h.append('#endif')
        for bi in range(nb):
            if bi == 0:
                h.append(f'#define {PFX}_BVAR_OFF_0 0U')
            else:
                prev_mac = _bvar_cap_macro(bi - 1)
                h.append(f'#define {PFX}_BVAR_OFF_{bi} ({PFX}_BVAR_OFF_{bi - 1} + {prev_mac})')
        last_mac = _bvar_cap_macro(nb - 1)
        h.append(f'#define {PFX}_BYTE_POOL_BYTES ({PFX}_BVAR_OFF_{nb - 1} + {last_mac})')
        h.append('')

    h.append(f'typedef struct {pfx}_machine {{')
    h.append('    int state;')
    h.append('    int64_t now_ms;')
    h.append(f'    int64_t v[{max(nsv, 1)}];')
    if nb > 0:
        h.append(f'    uint16_t blen[{nb}];')
        if packed_bpool:
            h.append(f'    uint8_t bpool[{PFX}_BYTE_POOL_BYTES];')
        else:
            h.append(f'    uint8_t bdata[{nb}][{PFX}_BYTE_CAP];')
    if nt > 0:
        h.append(f'    int64_t due[{nt}];')
        h.append(f'    uint8_t active[{nt}];')
    if has_text:
        h.append(f'    {pfx}_text_pool_t texts;')
    h.append(f'}} {pfx}_machine_t;')
    h.append('')
    if nb > 0:
        if packed_bpool:
            off_list = ', '.join(f'{PFX}_BVAR_OFF_{bi}' for bi in range(nb))
            cap_list = ', '.join(f'(uint16_t){_bvar_cap_macro(bi)}' for bi in range(nb))
            h.extend([
                f'static inline uint8_t *{pfx}_bvar_ptr({pfx}_machine_t *m, int bi) {{',
                f'    static const uint32_t offs[{nb}] = {{ {off_list} }};',
                '    return m->bpool + offs[bi];',
                '}',
                f'static inline const uint8_t *{pfx}_bvar_cptr(const {pfx}_machine_t *m, int bi) {{',
                f'    static const uint32_t offs[{nb}] = {{ {off_list} }};',
                '    return m->bpool + offs[bi];',
                '}',
                f'static inline uint16_t {pfx}_bvar_cap(int bi) {{',
                f'    static const uint16_t caps[{nb}] = {{ {cap_list} }};',
                '    return caps[bi];',
                '}',
                '',
            ])
        else:
            h.extend([
                f'static inline uint8_t *{pfx}_bvar_ptr({pfx}_machine_t *m, int bi) {{ return m->bdata[bi]; }}',
                f'static inline const uint8_t *{pfx}_bvar_cptr(const {pfx}_machine_t *m, int bi) {{ return m->bdata[bi]; }}',
                f'static inline uint16_t {pfx}_bvar_cap(int bi) {{ (void)bi; return (uint16_t){PFX}_BYTE_CAP; }}',
                '',
            ])
    h.append(f'typedef void (*{pfx}_emit_fn)(void *ctx, int msg_id, const fsa_val_t *fields, int nfields);')
    h.append('')
    h.extend([
        f'int {pfx}_init({pfx}_machine_t *m);',
        f'#if {PFX}_CHECK_INVARIANTS || !defined(FSA_SYSTEM_MODULE)',
        f'int {pfx}_check_invariants(const {pfx}_machine_t *m);',
        '#endif',
        f'int64_t {pfx}_next_due_ms(const {pfx}_machine_t *m);',
        f'int {pfx}_step_ws({pfx}_machine_t *m, int64_t now_ms, int event, '
        f'const fsa_val_t *args, int nargs, {pfx}_emit_fn on_emit, void *ctx, '
        f'fsa_arena_t *arena, {pfx}_machine_t *saved_buf, int *last_rule_out);',
        f'int {pfx}_tick_one_ws({pfx}_machine_t *m, int64_t up_to_ms, {pfx}_emit_fn on_emit, void *ctx, '
        f'fsa_arena_t *arena, {pfx}_machine_t *saved_buf, int *last_rule_out);',
        '#ifndef FSA_SYSTEM_MODULE',
        f'int {pfx}_step_with_arena({pfx}_machine_t *m, int64_t now_ms, int event, '
        f'const fsa_val_t *args, int nargs, {pfx}_emit_fn on_emit, void *ctx, '
        f'fsa_arena_t *arena, int *last_rule_out);',
        f'int {pfx}_step({pfx}_machine_t *m, int64_t now_ms, int event, '
        f'const fsa_val_t *args, int nargs, {pfx}_emit_fn on_emit, void *ctx, '
        f'int *last_rule_out);',
        f'int {pfx}_tick({pfx}_machine_t *m, int64_t now_ms, {pfx}_emit_fn on_emit, void *ctx);',
        f'int {pfx}_tick_one({pfx}_machine_t *m, int64_t up_to_ms, {pfx}_emit_fn on_emit, void *ctx, int *last_rule_out);',
        f'const char *{pfx}_string_literal(int64_t str_id);',
        '#endif',
    ])
    if debug_names:
        h.extend([
            f'const char *{pfx}_state_name(int state_id);',
            f'const char *{pfx}_event_name(int event_id);',
            f'const char *{pfx}_rule_name(int rule_id);',
            f'const char *{pfx}_msg_name(int msg_id);',
            f'const char *{pfx}_svar_name(int var_id);',
            f'const char *{pfx}_bvar_name(int var_id);',
        ])
    h.extend(['', f'#endif /* {PFX}_H */', ''])

    # Build source
    c = [
        f'/* Generated by Formal-Spec-Agent ({BACKEND_NAME}) — do not edit manually. */',
        f'#include "{pfx}.h"',
        '',
    ]

    if strings:
        c.append(f'static const char *const {pfx}_str_table[{len(strings)}] = {{')
        for s in strings:
            c.append(f'    {cstr(s)},')
        c.append('};')
        c.append(f'static const uint16_t {pfx}_str_len[{len(strings)}] = {{')
        c.append('    ' + ', '.join(f'{len(s.encode("utf-8"))}U' for s in strings))
        c.append('};')
        c.append('#ifndef FSA_SYSTEM_MODULE')
        c.append(f'const char *{pfx}_string_literal(int64_t str_id) {{')
        c.append(f'    (void){pfx}_str_len;')
        c.append(f'    if (str_id < 0 || str_id >= {PFX}_NUM_STRINGS) return "";')
        c.append(f'    return {pfx}_str_table[str_id];')
        c.append('}')
        c.append('#endif')
    else:
        c.append('#ifndef FSA_SYSTEM_MODULE')
        c.append(f'static const char *const {pfx}_str_table[1] = {{ "" }};')
        c.append(f'static const uint16_t {pfx}_str_len[1] = {{ 0U }};')
        c.append(f'const char *{pfx}_string_literal(int64_t str_id) {{')
        c.append(f'    (void)str_id; (void){pfx}_str_table; (void){pfx}_str_len;')
        c.append('    return "";')
        c.append('}')
        c.append('#endif')
    c.append('')

    if has_text:
        c.extend([
            f'static int {pfx}_text_find(const {pfx}_text_pool_t *pool, const uint8_t *s, size_t n) {{',
            '    for (int i = 0; i < pool->count; i++) {',
            '        if ((size_t)pool->len[i] == n && (n == 0 || memcmp(pool->data[i], s, n) == 0)) return i;',
            '    }',
            '    return -1;',
            '}',
            f'static int {pfx}_text_add({pfx}_text_pool_t *pool, const uint8_t *s, size_t n, int *err) {{',
            f'    if (!fsa_valid_utf8(s, n)) {{ if (!*err) *err = FSA_ERR_INVALID_ARG; return -1; }}',
            f'    int idx = {pfx}_text_find(pool, s, n);',
            '    if (idx >= 0) return idx;',
            f'    if (n > (size_t){PFX}_TEXT_CAP || pool->count >= {PFX}_TEXT_POOL_CAP) {{ if (!*err) *err = FSA_ERR_TEXT_CAP; return -1; }}',
            '    if (n) memcpy(pool->data[pool->count], s, n);',
            '    pool->len[pool->count] = (uint16_t)n;',
            '    return pool->count++;',
            '}',
            '',
        ])

    if debug_names:
        def emit_name_fn(fn_name, names):
            c.append(f'const char *{pfx}_{fn_name}(int id) {{')
            if names:
                c.append(f'    static const char *const tbl[{len(names)}] = {{ {", ".join(cstr(n) for n in names)} }};')
                c.append(f'    return (id >= 0 && id < {len(names)}) ? tbl[id] : "";')
            else:
                c.append('    (void)id; return "";')
            c.append('}')
        emit_name_fn('state_name', states)
        emit_name_fn('event_name', events)
        emit_name_fn('rule_name', [r['id'] for r in model['transitions']])
        emit_name_fn('msg_name', messages)
        emit_name_fn('svar_name', scalar_vars)
        emit_name_fn('bvar_name', byte_vars)
        c.append('')

    # Metadata tables
    ev_n = max(len(events), 1)
    c.append(f'static const uint8_t {pfx}_event_origin[{ev_n}] = {{ ' +
             (', '.join('1U' if public_events[e]['origin'] == 'timer' else '0U' for e in events) if events else '0U') + ' };')
    c.append(f'static const int {pfx}_event_nfields[{ev_n}] = {{ ' +
             (', '.join(str(len(public_events[e]['fields'])) for e in events) if events else '0') + ' };')
    max_ef = max((len(public_events[e]['fields']) for e in events), default=1)
    c.append(f'static const uint8_t {pfx}_event_kinds[{ev_n}][{max(max_ef, 1)}] = {{')
    if events:
        for e in events:
            row = [str(KINDS[k]) for k in public_events[e]['fields'].values()] or ['0']
            c.append('    { ' + ', '.join(row) + ' },')
    else:
        c.append('    { 0 },')
    c.append('};')
    if nt > 0:
        c.append(f'static const int {pfx}_timer_events[{nt}] = {{ ' +
                 ', '.join(str(events.index(model['timers'][t]['event'])) for t in timers) + ' };')
        if nt > 1:
            c.append(f'static const char *const {pfx}_timer_names[{nt}] = {{ ' +
                     ', '.join(cstr(t) for t in timers) + ' };')
    c.append('')

    # Placeholder for live shared pure helpers and parameterized templates
    shared_insert_idx = len(c)

    # Invariants
    c.append(f'#if {PFX}_CHECK_INVARIANTS || !defined(FSA_SYSTEM_MODULE)')
    c.append(f'static int {pfx}_check_inv_err(const {pfx}_machine_t *m, const fsa_rt_ctx_t *rt) {{')
    c.append('    const fsa_val_t *ev = NULL;')
    c.append('    (void)m; (void)ev; (void)rt;')
    for inv in model['invariants']:
        cond = exp(inv['assert'], None)
        c.append(f'    if (!({cond})) {{ if (!*rt->err) *rt->err = FSA_ERR_INVARIANT; return 0; }}')
        c.append('    if (*rt->err) return 0;')
    c.append('    return *rt->err == FSA_OK;')
    c.append('}')
    c.append('')
    c.append(f'int {pfx}_check_invariants(const {pfx}_machine_t *m) {{')
    c.append('    int err = FSA_OK;')
    c.append(f'    uint8_t scratch[{PFX}_STEP_SCRATCH_BYTES];')
    c.append(f'    fsa_arena_t arena = fsa_arena_make(scratch, {PFX}_STEP_SCRATCH_BYTES);')
    c.append(f'    fsa_rt_ctx_t rt = {{ &arena, &err, {PFX}_BYTE_CAP, NULL }};')
    c.append('    if (!m) return -FSA_ERR_INVALID_ARG;')
    c.append(f'    if (!{pfx}_check_inv_err(m, &rt)) return err ? -err : -FSA_ERR_INVARIANT;')
    c.append('    return FSA_OK;')
    c.append('}')
    c.append('#endif')
    inv_end_idx = len(c)
    c.append('')

    # Init
    c.append(f'int {pfx}_init({pfx}_machine_t *m) {{')
    c.append('    int err = FSA_OK;')
    c.append('    if (!m) return -FSA_ERR_INVALID_ARG;')
    c.append('    memset(m, 0, sizeof(*m));')
    c.append(f'    fsa_arena_t _init_arena = fsa_arena_make(NULL, 0U);')
    c.append(f'    fsa_rt_ctx_t _init_rt = {{ &_init_arena, &err, {PFX}_BYTE_CAP, NULL }};')
    c.append('    const fsa_rt_ctx_t *rt = &_init_rt;')
    c.append('    (void)rt;')
    if strings:
        c.append(f'    (void){pfx}_str_table; (void){pfx}_str_len;')
    init_st_idx = states.index(model["initial_state"])
    if init_st_idx != 0:
        c.append(f'    m->state = {init_st_idx};')
    if has_text:
        for s in strings:
            b = s.encode('utf-8')
            raw = ','.join(str(x) for x in b) or '0'
            c.append(f'    {pfx}_text_add(&m->texts, (const uint8_t[]){{{raw}}}, {len(b)}U, &err);')
    for n in scalar_vars:
        idx = scalar_vars.index(n)
        init_val = model['variables'][n]['initial']
        init_c = exp(init_val)
        if init_c not in ('0', 'INT64_C(0)'):
            c.append(f'    m->v[{idx}] = {init_c};')
    for n in byte_vars:
        bi = byte_vars.index(n)
        init_bytes = model['variables'][n]['initial']
        bcap_i = bvar_caps[bi]
        if len(init_bytes) > bcap_i:
            raise Unsupported(f'Initial byte variable {n} exceeds byte_cap={bcap_i}')
        if init_bytes:
            if all(b == 0 for b in init_bytes):
                c.append(f'    m->blen[{bi}] = {len(init_bytes)}U;')
            else:
                raw = ','.join(str(x) for x in init_bytes)
                c.append(
                    f'    {pfx}_assign_bvar(rt, m, {bi}, '
                    f'fsa_slice_make((const uint8_t[]){{{raw}}}, {len(init_bytes)}U));'
                )
    c.append('    if (err) return -err;')
    c.append(f'#if {PFX}_CHECK_INVARIANTS || !defined(FSA_SYSTEM_MODULE)')
    c.append(f'    return {pfx}_check_invariants(m);')
    c.append('#else')
    c.append('    return FSA_OK;')
    c.append('#endif')
    c.append('}')
    c.append('')

    # Emit helpers & Guard / Action functions (deduplicated)
    push_msg_helpers = {}
    if max_emits > 0:
        used_msg_names = {
            next(iter(a.values()))['message']
            for r in model['transitions']
            for a in r['actions']
            if next(iter(a)) in ('emit', 'emit_if')
        }
        c.append('typedef struct {')
        c.append('    int msg_id;')
        c.append('    int nfields;')
        c.append(f'    fsa_val_t fields[{max(max_msg_fields, 1)}];')
        c.append(f'}} {pfx}_pending_emit_t;')
        c.append('typedef struct {')
        c.append(f'    {pfx}_pending_emit_t *emits;')
        c.append('    int *nemits;')
        c.append('    int has_cb;')
        c.append('    const fsa_rt_ctx_t *rt;')
        c.append(f'}} {pfx}_emit_ctx_t;')
        c.extend([
            '',
            f'static void {pfx}_flush_emits(const {pfx}_pending_emit_t *emits, int nemits, {pfx}_emit_fn on_emit, void *ctx) {{',
            '    if (!on_emit) return;',
            '    for (int k = 0; k < nemits; k++) {',
            '        on_emit(ctx, emits[k].msg_id, emits[k].fields, emits[k].nfields);',
            '    }',
            '}',
        ])
        for mid, msg_name in enumerate(messages):
            if msg_name not in used_msg_names:
                continue
            mfields = model['messages'][msg_name]['fields']
            if 'string' in mfields.values():
                continue
            hname = f'{pfx}_push_msg_{mid}'
            push_msg_helpers[msg_name] = hname
            params = [f'{pfx}_emit_ctx_t *ec']
            for j, (_, fkind) in enumerate(mfields.items()):
                if fkind == 'bytes':
                    params.append(f'fsa_slice_t a{j}')
                elif fkind == 'bool':
                    params.append(f'int a{j}')
                elif fkind == 'seq32':
                    params.append(f'uint32_t a{j}')
                else:
                    params.append(f'int64_t a{j}')
            c.append(f'static void {hname}({", ".join(params)}) {{')
            c.append('    if (*ec->rt->err) return;')
            c.append(f'    {pfx}_pending_emit_t *pe = &ec->emits[(*ec->nemits)++];')
            c.append(f'    pe->msg_id = {mid};')
            c.append(f'    pe->nfields = {len(mfields)};')
            for j, (_, fkind) in enumerate(mfields.items()):
                if fkind == 'bytes':
                    c.append(f'    fsa_rt_pe_bytes(ec->rt, &pe->fields[{j}], a{j}, ec->has_cb);')
                elif fkind == 'bool':
                    c.append(f'    pe->fields[{j}] = fsa_val_bool(a{j});')
                elif fkind == 'seq32':
                    c.append(f'    pe->fields[{j}] = fsa_val_seq32(a{j});')
                else:
                    c.append(f'    pe->fields[{j}] = fsa_val_int(a{j});')
            c.append('}')
        etmpl_insert_idx = len(c)
        c.append('')
    else:
        etmpl_insert_idx = len(c)
    if nt > 0 and any(next(iter(a)) in ('arm', 'arm_if') for r in model['transitions'] for a in r['actions']):
        c.extend([
            f'static void {pfx}_arm_tmr({pfx}_machine_t *m, const fsa_rt_ctx_t *rt, int ti, int64_t delay) {{',
            '    if (*rt->err) return;',
            '    if (delay <= 0) { *rt->err = FSA_ERR_TIMER_DELAY; return; }',
            '    m->due[ti] = fsa_rt_add(rt, m->now_ms, delay);',
            '    if (!*rt->err) m->active[ti] = 1U;',
            '}',
            '',
        ])

    def render_val_with_tmpl(val_ast, ev_name, pre_lines, ind, tag):
        okey = (id(val_ast), ev_name)
        if okey not in tmpl_calls:
            return exp(val_ast, ev_name)
        tname, ptypes, arg_cts = tmpl_calls[okey]
        targs = ['m', 'ev', 'rt']
        for pid, (ptype, act_ct) in enumerate(zip(ptypes, arg_cts)):
            ac = render_tmpl_arg(act_ct)
            vname = f'_tp{tag}_{pid}'
            pre_lines.append(f'{ind}{ptype} {vname} = {ac};')
            targs.append(vname)
        return f'{tname}({", ".join(targs)})'

    guard_cache = {}
    guard_bodies = []
    rule_guard_idx = []
    for r in model['transitions']:
        ev = r['event']
        pre_g = []
        g_expr = render_val_with_tmpl(r['guard'], ev, pre_g, '            ', 'g')
        g_key = ('\n'.join(pre_g), g_expr)
        if g_key not in guard_cache:
            guard_cache[g_key] = len(guard_bodies)
            guard_bodies.append((pre_g, g_expr))
        rule_guard_idx.append(guard_cache[g_key])
    guard_start_idx = len(c)
    guard_end_idx = len(c)
    if guard_bodies:
        c.append(f'static int {pfx}_eval_guard(const {pfx}_machine_t *m, const fsa_val_t *ev, const fsa_rt_ctx_t *rt, int gidx) {{')
        c.append('    (void)m; (void)ev; (void)rt;')
        c.append('    switch (gidx) {')
        for gidx, (pre_g, gb) in enumerate(guard_bodies):
            if pre_g:
                c.append(f'        case {gidx}: {{')
                c.extend(pre_g)
                c.append(f'            return ({gb}) != 0;')
                c.append('        }')
            else:
                c.append(f'        case {gidx}: return ({gb}) != 0;')
        c.append('        default: return 0;')
        c.append('    }')
        guard_end_idx = len(c)
        c.append('}')
        c.append('')

    # Deduplicate rule action specs (parameterized by target state), then outline repeated action blocks
    unique_specs = []
    spec_index = {}
    rule_spec_idx = []
    rule_to_state = []
    for r in model['transitions']:
        ev = r['event']
        rule_emits = sum(1 for a in r['actions'] if next(iter(a)) in ('emit', 'emit_if'))
        units = []
        if any('let' in a for a in r['actions']):
            count = len(public_events[ev]['fields'])
            width = len(model['events'][ev]['fields'])
            if width - count > 256:
                raise Unsupported('Local frame exceeds 256 private slots')
            lines = [f'    fsa_val_t frame[{width}] = {{0}};']
            if count:
                lines.append(f'    memcpy(frame, ev, {count}U * sizeof(*ev));')
            lines.append('    ev = frame;')
            units.append((False, tuple(lines), None, None))
        for act in r['actions']:
            k, p = next(iter(act.items()))
            ulines = []
            outlinable = True
            if k == 'let':
                outlinable = False
                slot = p['slot']
                rhs = exp(p['value'], ev)
                if p['type'] == 'bytes':
                    rhs = f'fsa_arena_copy(rt->arena, {rhs}, rt->byte_cap, rt->err)'
                    ulines.append(f'    frame[{slot}].bytes = {rhs};')
                else:
                    ulines.append(f'    frame[{slot}].i64 = {rhs};')
                ulines.append('    if (*rt->err) return 0;')
            elif k == 'set':
                name = p['var']
                app_m = _match_bvar_append(p['value'], name, byte_cap) if name in byte_vars else None
                pre_t = []
                if app_m is not None:
                    cond_node, rhs_node, max_k = app_m
                    bi = byte_vars.index(name)
                    if cond_node is None:
                        val_c = render_val_with_tmpl(rhs_node, ev, pre_t, '        ', 's')
                        stmt = f'fsa_rt_bvar_append(rt, {pfx}_bvar_ptr(m, {bi}), &m->blen[{bi}], {pfx}_bvar_cap({bi}), {val_c}, UINT16_C({max_k}));'
                        if pre_t:
                            ulines.append('    {')
                            ulines.extend(pre_t)
                            ulines.append(f'        {stmt}')
                            ulines.append('    }')
                        else:
                            ulines.append(f'    {stmt}')
                    else:
                        cond_c = render_val_with_tmpl(cond_node, ev, pre_t, '        ', 'sc')
                        pre_rhs = []
                        val_c = render_val_with_tmpl(rhs_node, ev, pre_rhs, '            ', 's')
                        stmt = f'fsa_rt_bvar_append(rt, {pfx}_bvar_ptr(m, {bi}), &m->blen[{bi}], {pfx}_bvar_cap({bi}), {val_c}, UINT16_C({max_k}));'
                        if pre_t:
                            ulines.append('    {')
                            ulines.extend(pre_t)
                            ulines.append(f'        if ({cond_c}) {{')
                            ulines.extend(pre_rhs)
                            ulines.append(f'            {stmt}')
                            ulines.append('        }')
                            ulines.append('    }')
                        else:
                            ulines.append(f'    if ({cond_c}) {{')
                            ulines.extend(pre_rhs)
                            ulines.append(f'        {stmt}')
                            ulines.append('    }')
                else:
                    val_c = render_val_with_tmpl(p['value'], ev, pre_t, '        ', 's')
                    if name in byte_vars:
                        bi = byte_vars.index(name)
                        stmt = f'{pfx}_assign_bvar(rt, m, {bi}, {val_c});'
                    else:
                        si = scalar_vars.index(name)
                        stmt = f'm->v[{si}] = {val_c};'
                    if pre_t:
                        ulines.append('    {')
                        ulines.extend(pre_t)
                        ulines.append(f'        {stmt}')
                        ulines.append('    }')
                    else:
                        ulines.append(f'    {stmt}')
            elif k in ('emit', 'emit_if'):
                indent = '    '
                if k == 'emit_if':
                    ulines.append(f'    if ({exp(p["when"], ev)}) {{')
                    indent = '        '
                msg_name = p['message']
                mid = messages.index(msg_name)
                mfields = model['messages'][msg_name]['fields']
                if (id(act), ev) in etmpl_calls:
                    etname, ptypes, arg_cts = etmpl_calls[(id(act), ev)]
                    ulines.append(f'{indent}if (!*rt->err) {{' if k == 'emit_if' else f'{indent}{{')
                    et_args = ['m', 'ev', 'ec']
                    for pid, (ptype, act_ct) in enumerate(zip(ptypes, arg_cts)):
                        ac = render_tmpl_arg(act_ct)
                        vname = f'_tep_{pid}'
                        ulines.append(f'{indent}    {ptype} {vname} = {ac};')
                        et_args.append(vname)
                    ulines.append(f'{indent}    {etname}({", ".join(et_args)});')
                elif msg_name in push_msg_helpers:
                    ulines.append(f'{indent}if (!*rt->err) {{' if k == 'emit_if' else f'{indent}{{')
                    call_args = ['ec']
                    for j, (fname, fkind) in enumerate(mfields.items()):
                        pre_t = []
                        val_c = render_val_with_tmpl(p['fields'][fname], ev, pre_t, indent + '    ', f'f{j}')
                        ulines.extend(pre_t)
                        if fkind == 'bytes':
                            ulines.append(f'{indent}    fsa_slice_t _ef{j} = {val_c};')
                        elif fkind == 'bool':
                            ulines.append(f'{indent}    int _ef{j} = (int)({val_c});')
                        elif fkind == 'seq32':
                            ulines.append(f'{indent}    uint32_t _ef{j} = (uint32_t)({val_c});')
                        else:
                            ulines.append(f'{indent}    int64_t _ef{j} = {val_c};')
                        call_args.append(f'_ef{j}')
                    ulines.append(f'{indent}    {push_msg_helpers[msg_name]}({", ".join(call_args)});')
                else:
                    ulines.append(f'{indent}if (!*rt->err) {{')
                    ulines.append(f'{indent}    {pfx}_pending_emit_t *pe = &ec->emits[(*ec->nemits)++];')
                    ulines.append(f'{indent}    pe->msg_id = {mid};')
                    ulines.append(f'{indent}    pe->nfields = {len(mfields)};')
                    for j, (fname, fkind) in enumerate(mfields.items()):
                        pre_t = []
                        val_c = render_val_with_tmpl(p['fields'][fname], ev, pre_t, indent + '    ', f'f{j}')
                        ulines.extend(pre_t)
                        if fkind == 'bytes':
                            ulines.append(f'{indent}    fsa_rt_pe_bytes(rt, &pe->fields[{j}], {val_c}, ec->has_cb);')
                        elif fkind == 'bool':
                            ulines.append(f'{indent}    pe->fields[{j}] = fsa_val_bool((int)({val_c}));')
                        elif fkind == 'seq32':
                            ulines.append(f'{indent}    pe->fields[{j}] = fsa_val_seq32((uint32_t)({val_c}));')
                        elif fkind == 'string':
                            ulines.append(f'{indent}    {{ int64_t sid = {val_c};')
                            if has_text:
                                ulines.append(
                                    f'{indent}      if (sid < 0 || sid >= m->texts.count) {{ if (!*rt->err) *rt->err = FSA_ERR_STRING_DOMAIN; }}'
                                )
                                ulines.append(
                                    f'{indent}      else if (ec->has_cb) {{ pe->fields[{j}] = fsa_val_str(m->texts.data[sid], m->texts.len[sid]); pe->fields[{j}].i64 = sid; }}'
                                )
                            else:
                                ulines.append(
                                    f'{indent}      if (sid < 0 || sid >= {PFX}_NUM_STRINGS) {{ if (!*rt->err) *rt->err = FSA_ERR_STRING_DOMAIN; }}'
                                )
                                ulines.append(
                                    f'{indent}      else if (ec->has_cb) {{ pe->fields[{j}] = fsa_val_str({pfx}_str_table[sid], {pfx}_str_len[sid]); pe->fields[{j}].i64 = sid; }}'
                                )
                            ulines.append(f'{indent}    }}')
                        else:
                            ulines.append(f'{indent}    pe->fields[{j}] = fsa_val_int({val_c});')
                ulines.append(f'{indent}}}')
                if k == 'emit_if':
                    ulines.append('    }')
            elif k in ('arm', 'arm_if'):
                ti = timers.index(p['timer'])
                if k == 'arm_if':
                    ulines.append(f'    if ({exp(p["when"], ev)}) {pfx}_arm_tmr(m, rt, {ti}, {exp(p["delay_ms"], ev)});')
                else:
                    ulines.append(f'    {pfx}_arm_tmr(m, rt, {ti}, {exp(p["delay_ms"], ev)});')
            elif k in ('cancel', 'cancel_if'):
                tname = p if k == 'cancel' else p['timer']
                ti = timers.index(tname)
                if k == 'cancel_if':
                    ulines.append(f'    if ({exp(p["when"], ev)}) m->active[{ti}] = 0U;')
                else:
                    ulines.append(f'    m->active[{ti}] = 0U;')
            zidx = None
            tzidx = None
            if k == 'set' and not pre_t and name not in byte_vars and val_c in ('0', 'INT64_C(0)') and si < 256:
                zidx = si
            elif k == 'cancel':
                tzidx = ti
            units.append((outlinable, tuple(ulines), zidx, tzidx))

        # Coalesce runs of >= 4 consecutive pure scalar zero writes into fsa_zero_svars()
        # and full all-timer cancel runs (when nt >= 4) into memset(m->active, 0, sizeof(m->active)).
        coalesced = []
        ui = 0
        while ui < len(units):
            if units[ui][2] is not None:
                uj = ui
                while uj < len(units) and units[uj][2] is not None:
                    uj += 1
                if uj - ui >= 4:
                    zbytes = ', '.join(str(units[uk][2]) + 'U' for uk in range(ui, uj))
                    coalesced.append((True, (f'    {{ static const uint8_t _z[] = {{ {zbytes} }}; fsa_zero_svars(m->v, _z, sizeof(_z)); }}',)))
                else:
                    for uk in range(ui, uj):
                        coalesced.append((units[uk][0], units[uk][1]))
                ui = uj
            elif units[ui][3] is not None and nt >= 4:
                uj = ui
                while uj < len(units) and units[uj][3] is not None:
                    uj += 1
                if {units[uk][3] for uk in range(ui, uj)} == set(range(nt)):
                    coalesced.append((True, ('    memset(m->active, 0, sizeof(m->active));',)))
                else:
                    for uk in range(ui, uj):
                        coalesced.append((units[uk][0], units[uk][1]))
                ui = uj
            else:
                coalesced.append((units[ui][0], units[ui][1]))
                ui += 1
        units = coalesced
        to_st = states.index(r['to'])
        rule_to_state.append(to_st)
        skey = (rule_emits, tuple(units))
        if skey not in spec_index:
            spec_index[skey] = len(unique_specs)
            unique_specs.append([rule_emits, list(units)])
        rule_spec_idx.append(spec_index[skey])

    # Greedy contiguous action-block outlining over all action units (including emits)
    act_blk_defs = []
    blk_canonical_args = 'm, ev, ec, rt' if max_emits > 0 else 'm, ev, rt'
    for b_idx in range(64):
        seq_occ = defaultdict(list)
        for uid, (_, units_list) in enumerate(unique_specs):
            n = len(units_list)
            seen_in_u = set()
            i = 0
            while i < n:
                if not units_list[i][0]:
                    i += 1
                    continue
                j = i
                while j < n and units_list[j][0]:
                    j += 1
                if j - i >= 2:
                    for s in range(i, j - 1):
                        for e_idx in range(s + 2, min(j + 1, s + 64)):
                            seq = tuple(units_list[s:e_idx])
                            if seq not in seen_in_u:
                                seen_in_u.add(seq)
                                seq_occ[seq].append((uid, s, e_idx))
                i = j
        best_score = 0
        best_seq = None
        for seq, occs in seq_occ.items():
            freq = 0
            for uid in {o[0] for o in occs}:
                ul = unique_specs[uid][1]
                k = 0
                L = len(seq)
                while k + L <= len(ul):
                    if tuple(ul[k:k + L]) == seq:
                        freq += 1
                        k += L
                    else:
                        k += 1
            if freq >= 2:
                seq_chars = sum(sum(len(ln) for ln in u[1]) for u in seq)
                score = (seq_chars - 45) * (freq - 1) - 80
                if score > best_score:
                    best_score = score
                    best_seq = seq
        if best_score < 80 or best_seq is None:
            break
        bfn = f'{pfx}_act_blk_{b_idx}'
        call_unit = (True, (f'    {bfn}({blk_canonical_args});',))
        act_blk_defs.append((bfn, list(best_seq)))
        L = len(best_seq)
        for spec in unique_specs:
            old_u = spec[1]
            new_u = []
            k = 0
            while k < len(old_u):
                if k + L <= len(old_u) and tuple(old_u[k:k + L]) == best_seq:
                    new_u.append(call_unit)
                    k += L
                else:
                    new_u.append(old_u[k])
                    k += 1
            spec[1] = new_u

    def _coalesce_rep_calls(units_list):
        out = []
        i = 0
        n = len(units_list)
        while i < n:
            u = units_list[i]
            j = i + 1
            if u[0] and len(u[1]) == 1 and f'{pfx}_act_blk_' in u[1][0]:
                while j < n and units_list[j] == u:
                    j += 1
            cnt = j - i
            if cnt >= 3:
                stmt = u[1][0].strip()
                out.append((True, (f'    for (int _rep = 0; _rep < {cnt}; _rep++) {stmt}',)))
                i = j
            else:
                out.append(u)
                i += 1
        return out

    act_blk_cseqs = [(bfn, _coalesce_rep_calls(bseq)) for bfn, bseq in act_blk_defs]
    act_blk_insert_idx = len(c)

    for spec in unique_specs:
        spec[1] = _coalesce_rep_calls(spec[1])

    if unique_specs:
        c.append(
            f'static int {pfx}_run_action({pfx}_machine_t *m, const fsa_val_t *ev, int aidx, int next_st, '
            f'{pfx}_emit_fn on_emit, void *ctx, const fsa_rt_ctx_t *rt) {{'
        )
        c.append('    (void)m; (void)ev; (void)on_emit; (void)ctx; (void)rt;')
        if max_emits > 0:
            c.append(f'    {pfx}_pending_emit_t emits[{max_emits}];')
            c.append('    int nemits = 0;')
            c.append('    memset(emits, 0, sizeof(emits));')
            c.append(f'    {pfx}_emit_ctx_t _ec_val = {{ emits, &nemits, on_emit != NULL, rt }};')
            c.append(f'    {pfx}_emit_ctx_t *ec = &_ec_val;')
            c.append('    (void)ec;')
        c.append('    switch (aidx) {')
        for uid, (_, units_list) in enumerate(unique_specs):
            c.append(f'        case {uid}: {{')
            for _, ulines in units_list:
                for uln in ulines:
                    c.append('        ' + uln)
            c.append('            break;')
            c.append('        }')
        c.append('        default: *rt->err = FSA_ERR_INVALID_ARG; return 0;')
        c.append('    }')
        c.append('    if (*rt->err) return 0;')
        c.append('    m->state = next_st;')
        c.append(f'#if {PFX}_CHECK_INVARIANTS')
        c.append(f'    if (!{pfx}_check_inv_err(m, rt)) return 0;')
        c.append('#endif')
        if max_emits > 0:
            c.append(f'    {pfx}_flush_emits(emits, nemits, on_emit, ctx);')
        c.append('    return *rt->err == FSA_OK;')
        c.append('}')
        c.append('')

    # Precompute decision trees per (state_idx, event_idx)
    constraints_by_rule = [_extract_eq_constraints(r['guard'], model, strings) for r in model['transitions']]
    buckets_se = defaultdict(list)
    for idx, r in enumerate(model['transitions']):
        buckets_se[(states.index(r['from']), events.index(r['event']))].append(idx)
    trees_se = {
        k: _partition_rules(rlist, constraints_by_rule, set())
        for k, rlist in buckets_se.items()
    }

    leaf_bucket_map = {}
    leaf_bucket_list = []

    def collect_leaf_buckets(node):
        tag = node[0]
        if tag == 'empty':
            return
        if tag == 'leaf':
            if node[1]:
                tkey = tuple(node[1])
                if tkey not in leaf_bucket_map:
                    leaf_bucket_map[tkey] = len(leaf_bucket_list)
                    leaf_bucket_list.append(tkey)
            return
        _, _, cases, default_node = node
        for _, child in cases:
            collect_leaf_buckets(child)
        collect_leaf_buckets(default_node)

    for sidx in range(len(states)):
        for ev_i in sorted(ev_i for (st_i, ev_i) in trees_se if st_i == sidx):
            collect_leaf_buckets(trees_se[(sidx, ev_i)])

    switch_se = {
        (s, e): tree for (s, e), tree in trees_se.items() if tree[0] == 'switch'
    }

    if (events or nt > 0) and model['transitions']:
        c.extend([
            f'static const uint16_t {pfx}_rule_gidx[] = {{ {", ".join(str(x) + "U" for x in rule_guard_idx)} }};',
            f'static const uint16_t {pfx}_rule_aidx[] = {{ {", ".join(str(x) + "U" for x in rule_spec_idx)} }};',
            f'static const uint16_t {pfx}_rule_to_state[] = {{ {", ".join(str(x) + "U" for x in rule_to_state)} }};',
        ])
        flat_bkt_rules = []
        bkt_offs = []
        bkt_lens = []
        for bkt in leaf_bucket_list:
            bkt_offs.append(len(flat_bkt_rules))
            bkt_lens.append(len(bkt))
            flat_bkt_rules.extend(bkt)
        if flat_bkt_rules:
            c.append(f'static const uint16_t {pfx}_bkt_rules[] = {{ {", ".join(str(r) + "U" for r in flat_bkt_rules)} }};')
            c.append(f'static const uint16_t {pfx}_bkt_off[] = {{ {", ".join(str(o) + "U" for o in bkt_offs)} }};')
            c.append(f'static const uint16_t {pfx}_bkt_len[] = {{ {", ".join(str(ln) + "U" for ln in bkt_lens)} }};')
        ev_dim = max(len(events), 1)
        c.append(f'static const int16_t {pfx}_se_bkt[{len(states)}][{ev_dim}] = {{')
        for sidx in range(len(states)):
            row = []
            for ev_i in range(ev_dim):
                tr = trees_se.get((sidx, ev_i))
                if tr is not None and tr[0] == 'leaf' and tr[1]:
                    row.append(str(leaf_bucket_map[tuple(tr[1])]))
                else:
                    row.append('-1')
            c.append('    { ' + ', '.join(row) + ' },')
        c.append('};')
        c.extend([
            f'static void {pfx}_eval_bucket(const {pfx}_machine_t *m, const fsa_val_t *ev, const fsa_rt_ctx_t *rt, '
            f'uint32_t saved_used, const uint16_t *rlist, int n, int *match, int *count) {{',
            '    (void)count;',
            '    for (int i = 0; i < n; i++) {',
            '        uint16_t r = rlist[i];',
            '        fsa_arena_rewind(rt->arena, saved_used);',
            f'        if ({pfx}_eval_guard(m, ev, rt, (int){pfx}_rule_gidx[r])) {{',
            f'#if {PFX}_CHECK_CONFLICTS',
            '            *match = (int)r;',
            '            (*count)++;',
            '#else',
            '            *match = (int)r;',
            '            return;',
            '#endif',
            '        }',
            '    }',
            '}',
            '',
        ])

    def emit_leaf_eval(lines_out, rules_list, ind):
        if not rules_list:
            return
        bid = leaf_bucket_map[tuple(rules_list)]
        lines_out.append(
            f'{ind}{pfx}_eval_bucket(m, ev, grt, saved_used, '
            f'&{pfx}_bkt_rules[{pfx}_bkt_off[{bid}]], (int){pfx}_bkt_len[{bid}], &match, &count);'
        )
        lines_out.append(f'{ind}#if !{PFX}_CHECK_CONFLICTS')
        lines_out.append(f'{ind}if (match >= 0) goto matched;')
        lines_out.append(f'{ind}#endif')

    def emit_tree(lines_out, node, ind):
        tag = node[0]
        if tag == 'empty':
            return
        if tag == 'leaf':
            emit_leaf_eval(lines_out, node[1], ind)
            return
        _, var_name, cases, default_node = node
        sv_idx = scalar_vars.index(var_name)
        lines_out.append(f'{ind}switch (m->v[{sv_idx}]) {{')
        for val, child in cases:
            lines_out.append(f'{ind}    case {integer(val)}: {{')
            emit_tree(lines_out, child, ind + '        ')
            lines_out.append(f'{ind}        break;')
            lines_out.append(f'{ind}    }}')
        if default_node[0] != 'empty':
            lines_out.append(f'{ind}    default: {{')
            emit_tree(lines_out, default_node, ind + '        ')
            lines_out.append(f'{ind}        break;')
            lines_out.append(f'{ind}    }}')
        lines_out.append(f'{ind}}}')

    if events or nt > 0:
        # Fast O(1) decision-tree + 2D table fire dispatcher
        c.append(
            f'static int {pfx}_fire({pfx}_machine_t *m, int event, const fsa_val_t *ev, '
            f'int expiring, {pfx}_emit_fn on_emit, void *ctx, int *last_rule_out, const fsa_rt_ctx_t *rt) {{'
        )
        if not model['transitions']:
            c.append('    (void)m; (void)event; (void)ev; (void)expiring; (void)on_emit; (void)ctx; (void)last_rule_out;')
            c.append('    *rt->err = FSA_ERR_UNCOVERED;')
            c.append('    return 0;')
            c.append('}')
            c.append('')
        else:
            c.append('    (void)event; (void)ev; (void)on_emit; (void)ctx; (void)last_rule_out;')
            c.append('    int match = -1;')
            c.append('    int count = 0;')
            c.append('    int handled = 0;')
            c.append('    (void)count;')
            c.append('    uint32_t saved_used = rt->arena->used;')
            c.append('    uint8_t saved_nr = rt->arena->no_retain;')
            c.append('    rt->arena->no_retain = 1U;')
            c.append(f'#if {PFX}_GUARD_MEMO_COUNT > 0')
            c.append(f'    int64_t _gvals[{PFX}_GUARD_MEMO_COUNT];')
            c.append('    fsa_guard_memo_t _gm = { UINT32_C(0), _gvals };')
            c.append('    fsa_rt_ctx_t _grt = *rt;')
            c.append('    _grt.memo = &_gm;')
            c.append('    const fsa_rt_ctx_t *grt = &_grt;')
            c.append('#else')
            c.append('    const fsa_rt_ctx_t *grt = rt;')
            c.append('#endif')
            c.append('    (void)grt;')
            if switch_se:
                c.append('    switch (m->state) {')
                for sidx in sorted({s for (s, _) in switch_se}):
                    c.append(f'        case {sidx}: {{')
                    c.append('            switch (event) {')
                    for ev_i in sorted(e for (s, e) in switch_se if s == sidx):
                        c.append(f'                case {ev_i}: {{')
                        c.append('                    handled = 1;')
                        emit_tree(c, switch_se[(sidx, ev_i)], '                    ')
                        c.append('                    break;')
                        c.append('                }')
                    c.append('                default: break;')
                    c.append('            }')
                    c.append('            break;')
                    c.append('        }')
                c.append('        default: break;')
                c.append('    }')
            c.append(f'    if (!handled && m->state >= 0 && m->state < {len(states)} && event >= 0 && event < {ev_dim}) {{')
            c.append(f'        int16_t bid = {pfx}_se_bkt[m->state][event];')
            if flat_bkt_rules:
                c.append('        if (bid >= 0) {')
                c.append(
                    f'            {pfx}_eval_bucket(m, ev, grt, saved_used, '
                    f'&{pfx}_bkt_rules[{pfx}_bkt_off[bid]], (int){pfx}_bkt_len[bid], &match, &count);'
                )
                c.append('        }')
            else:
                c.append('        (void)bid;')
            c.append('    }')
            if switch_se:
                c.append(f'#if !{PFX}_CHECK_CONFLICTS')
                c.append('    goto done_scan;')
                c.append('matched:')
                c.append('    (void)0;')
                c.append('done_scan:')
                c.append('#endif')
            c.append('    rt->arena->no_retain = saved_nr;')
            c.append('    if (*rt->err) return 0;')
            c.append(f'#if {PFX}_CHECK_CONFLICTS')
            c.append('    if (count != 1) { *rt->err = count ? FSA_ERR_CONFLICT : FSA_ERR_UNCOVERED; return 0; }')
            c.append('#else')
            c.append('    if (match < 0) { *rt->err = FSA_ERR_UNCOVERED; return 0; }')
            c.append('#endif')
            if nt > 0:
                c.append('    if (expiring >= 0) m->active[expiring] = 0U;')
            else:
                c.append('    (void)expiring;')
            c.append('    if (last_rule_out) *last_rule_out = match;')
            c.append('    fsa_arena_rewind(rt->arena, saved_used);')
            c.append(
                f'    return {pfx}_run_action(m, ev, (int){pfx}_rule_aidx[match], (int){pfx}_rule_to_state[match], '
                f'on_emit, ctx, rt);'
            )
            c.append('}')
            c.append('')

    # Timer query & advance
    c.append(f'int64_t {pfx}_next_due_ms(const {pfx}_machine_t *m) {{')
    if nt == 0:
        c.append('    (void)m; return -1;')
    elif nt == 1:
        c.append('    if (!m) return -1;')
        c.append('    return m->active[0] ? m->due[0] : -1;')
    else:
        c.append('    int next = -1;')
        c.append('    if (!m) return -1;')
        c.append(f'    for (int i = 0; i < {nt}; i++) {{')
        c.append('        if (m->active[i] && (next < 0 || m->due[i] < m->due[next])) next = i;')
        c.append('    }')
        c.append('    return next >= 0 ? m->due[next] : -1;')
    c.append('}')
    c.append('')

    c.append(
        f'static int {pfx}_advance_one({pfx}_machine_t *m, int64_t at_ms, '
        f'{pfx}_emit_fn on_emit, void *ctx, int *last_rule_out, const fsa_rt_ctx_t *rt) {{'
    )
    c.append('    if (at_ms < m->now_ms) { *rt->err = FSA_ERR_NONMONOTONIC; return -1; }')
    if nt == 0:
        c.append('    (void)on_emit; (void)ctx; (void)last_rule_out; (void)rt;')
        c.append('    m->now_ms = at_ms;')
        c.append('    return 0;')
    elif nt == 1:
        c.append(f'    static const fsa_val_t zero_ev[{max(max_ef, 1)}] = {{0}};')
        c.append('    if (!m->active[0] || m->due[0] > at_ms) {')
        c.append('        m->now_ms = at_ms;')
        c.append('        return 0;')
        c.append('    }')
        c.append('    m->now_ms = m->due[0];')
        c.append('    {')
        c.append('        uint32_t adv_saved = rt->arena->used;')
        c.append(f'        int fired = {pfx}_fire(m, {pfx}_timer_events[0], zero_ev, 0, on_emit, ctx, last_rule_out, rt);')
        c.append('        fsa_arena_rewind(rt->arena, adv_saved);')
        c.append('        if (!fired) return -1;')
        c.append('    }')
        c.append('    return 1;')
    else:
        c.append(f'    static const fsa_val_t zero_ev[{max(max_ef, 1)}] = {{0}};')
        c.append('    int next = -1;')
        c.append(f'    for (int i = 0; i < {nt}; i++) {{')
        c.append('        if (m->active[i] && (next < 0 || m->due[i] < m->due[next] ||')
        c.append(f'            (m->due[i] == m->due[next] && strcmp({pfx}_timer_names[i], {pfx}_timer_names[next]) < 0))) next = i;')
        c.append('    }')
        c.append('    if (next < 0 || m->due[next] > at_ms) {')
        c.append('        m->now_ms = at_ms;')
        c.append('        return 0;')
        c.append('    }')
        c.append('    m->now_ms = m->due[next];')
        c.append('    {')
        c.append('        uint32_t adv_saved = rt->arena->used;')
        c.append(f'        int fired = {pfx}_fire(m, {pfx}_timer_events[next], zero_ev, next, on_emit, ctx, last_rule_out, rt);')
        c.append('        fsa_arena_rewind(rt->arena, adv_saved);')
        c.append('        if (!fired) return -1;')
        c.append('    }')
        c.append('    return 1;')
    c.append('}')
    c.append('')

    c.append(
        f'static int {pfx}_advance({pfx}_machine_t *m, int64_t at_ms, '
        f'{pfx}_emit_fn on_emit, void *ctx, const fsa_rt_ctx_t *rt) {{'
    )
    if nt == 0:
        c.append(f'    return {pfx}_advance_one(m, at_ms, on_emit, ctx, NULL, rt) >= 0;')
    else:
        c.append('    int steps = 0;')
        c.append('    for (;;) {')
        c.append(f'        if (steps >= 4096) {{ int64_t nd = {pfx}_next_due_ms(m); if (nd >= 0 && nd <= at_ms) {{ *rt->err = FSA_ERR_TIMER_STEPS; return 0; }} }}')
        c.append(f'        int rc = {pfx}_advance_one(m, at_ms, on_emit, ctx, NULL, rt);')
        c.append('        if (rc < 0) return 0;')
        c.append('        if (rc == 0) break;')
        c.append('        steps++;')
        c.append('    }')
        c.append('    return 1;')
    c.append('}')
    c.append('')

    # An external dispatch can commit several timer transitions before a
    # later failure. Preflight only batches with callbacks and due timers.
    transactional = model['ir_version'] == '0.7' and nt > 0 and max_emits > 0
    signature = (
        f'int {pfx}_step_ws({pfx}_machine_t *m, int64_t now_ms, int event, '
        f'const fsa_val_t *args, int nargs, {pfx}_emit_fn on_emit, void *ctx, '
        f'fsa_arena_t *arena, {pfx}_machine_t *saved_buf, int *last_rule_out) {{'
    )
    if transactional:
        c.append('static ' + signature.replace(f'{pfx}_step_ws(', f'{pfx}_step_impl('))
    else:
        c.append(signature)
    c.append('    int err = FSA_OK;')
    if events:
        c.append(f'    fsa_val_t ev_norm[{max(max_ef, 1)}] = {{0}};')
    c.append('    if (!m || !arena || !arena->buf) return -FSA_ERR_INVALID_ARG;')
    c.append('    uint32_t entry_used = arena->used;')
    c.append(f'    fsa_rt_ctx_t rt = {{ arena, &err, {PFX}_BYTE_CAP, NULL }};')
    c.append(f'#if {PFX}_ATOMIC_ROLLBACK')
    c.append('    if (!saved_buf) return -FSA_ERR_INVALID_ARG;')
    c.append('#endif')
    c.append('    if (last_rule_out) *last_rule_out = -1;')
    if not events:
        c.append(f'    (void){pfx}_event_origin; (void){pfx}_event_nfields; (void){pfx}_event_kinds; (void)args;')
        c.append('    if (event >= 0 || nargs != 0) return -FSA_ERR_INVALID_ARG;')
        c.append(f'#if {PFX}_ATOMIC_ROLLBACK')
        c.append('    *saved_buf = *m;')
        c.append('#else')
        c.append('    (void)saved_buf;')
        c.append('#endif')
    elif not has_text:
        c.append(
            f'    err = fsa_norm_event_args(event, {PFX}_NUM_EVENTS, {pfx}_event_origin, '
            f'{pfx}_event_nfields, &{pfx}_event_kinds[0][0], {max(max_ef, 1)}, args, nargs, {PFX}_BYTE_CAP, ev_norm);'
        )
        c.append('    if (err) return -err;')
        c.append(f'#if {PFX}_ATOMIC_ROLLBACK')
        c.append('    *saved_buf = *m;')
        c.append('#else')
        c.append('    (void)saved_buf;')
        c.append('#endif')
    else:
        c.append('    memset(ev_norm, 0, sizeof(ev_norm));')
        c.append('    if (event >= 0) {')
        c.append(f'        if (event >= {PFX}_NUM_EVENTS) return -FSA_ERR_INVALID_ARG;')
        c.append(f'        if ({pfx}_event_origin[event]) return -FSA_ERR_INVALID_ARG;')
        c.append(f'        if (nargs != {pfx}_event_nfields[event] || (nargs > 0 && !args)) return -FSA_ERR_INVALID_ARG;')
        c.append('    } else if (nargs != 0) {')
        c.append('        return -FSA_ERR_INVALID_ARG;')
        c.append('    }')
        c.append(f'#if {PFX}_ATOMIC_ROLLBACK')
        c.append('    *saved_buf = *m;')
        c.append('#else')
        c.append('    (void)saved_buf;')
        c.append('#endif')
        c.append('    if (event >= 0) {')
        c.append('        for (int i = 0; i < nargs; i++) {')
        c.append(f'            uint8_t k = {pfx}_event_kinds[event][i];')
        c.append('            if (args[i].kind != k) { err = FSA_ERR_INVALID_ARG; goto fail; }')
        c.append('            ev_norm[i] = args[i];')
        c.append(f'            if (k == FSA_KIND_BYTES) {{ if (args[i].bytes.len > 0 && !args[i].bytes.ptr) {{ err = FSA_ERR_INVALID_ARG; goto fail; }} if ((size_t)args[i].bytes.len > (size_t){PFX}_BYTE_CAP) {{ err = FSA_ERR_BYTE_CAP; goto fail; }} }}')
        c.append('            else if (k == FSA_KIND_BOOL) { if (args[i].i64 != 0 && args[i].i64 != 1) { err = FSA_ERR_INVALID_ARG; goto fail; } }')
        c.append('            else if (k == FSA_KIND_SEQ32) { if (args[i].i64 < 0 || args[i].i64 >= FSA_SEQ_MOD) { err = FSA_ERR_INVALID_ARG; goto fail; } }')
        c.append('            else if (k == FSA_KIND_STRING) {')
        c.append('                if (args[i].bytes.ptr) {')
        c.append(f'                    int sid = {pfx}_text_add(&m->texts, args[i].bytes.ptr, args[i].bytes.len, &err);')
        c.append('                    if (err) goto fail;')
        c.append('                    ev_norm[i].i64 = (int64_t)sid;')
        c.append('                } else if (args[i].bytes.len > 0) {')
        c.append('                    err = FSA_ERR_INVALID_ARG; goto fail;')
        c.append('                } else if (args[i].i64 < 0 || args[i].i64 >= m->texts.count) {')
        c.append('                    err = FSA_ERR_STRING_DOMAIN; goto fail;')
        c.append('                }')
        c.append('            }')
        c.append('        }')
        c.append('    }')
    c.append('    {')
    c.append('        uint8_t saved_nr = arena->no_retain;')
    c.append('        arena->no_retain = 1U;')
    c.append(f'        int adv_ok = {pfx}_advance(m, now_ms, on_emit, ctx, &rt);')
    c.append('        arena->no_retain = saved_nr;')
    c.append('        if (!adv_ok) goto fail;')
    c.append('    }')
    c.append('    fsa_arena_rewind(arena, entry_used);')
    if events:
        c.append('    if (event >= 0) {')
        c.append(f'        if (!{pfx}_fire(m, event, ev_norm, -1, on_emit, ctx, last_rule_out, &rt)) goto fail;')
        c.append('    }')
        c.append(f'#if {PFX}_CHECK_INVARIANTS')
        c.append('    else {')
        c.append(f'        if (!{pfx}_check_inv_err(m, &rt)) goto fail;')
        c.append('    }')
        c.append('#endif')
    else:
        c.append(f'#if {PFX}_CHECK_INVARIANTS')
        c.append(f'    if (!{pfx}_check_inv_err(m, &rt)) goto fail;')
        c.append('#endif')
    c.append('    return FSA_OK;')
    c.append('fail:')
    c.append(f'#if {PFX}_ATOMIC_ROLLBACK')
    c.append('    *m = *saved_buf;')
    if model['ir_version'] == '0.7':
        c.append('    if (last_rule_out) *last_rule_out = -1;')
    c.append('#endif')
    c.append('    return err ? -err : -FSA_ERR_INVALID_ARG;')
    c.append('}')
    c.append('')

    if transactional:
        c.extend([
            f'#if {PFX}_ATOMIC_ROLLBACK',
            f'static void {pfx}_discard(void *ctx, int id, const fsa_val_t *v, int n) {{',
            '    (void)ctx; (void)id; (void)v; (void)n;',
            '}',
            '#endif',
            signature,
            f'#if {PFX}_ATOMIC_ROLLBACK',
            '    if (!m || !arena || !saved_buf || saved_buf == m) return -FSA_ERR_INVALID_ARG;',
            f'    int64_t due = {pfx}_next_due_ms(m);',
            '    if (on_emit && due >= 0 && due <= now_ms) {',
            '        fsa_arena_t probe = *arena;',
            '        if (last_rule_out) *last_rule_out = -1;',
            '        *saved_buf = *m;',
            f'        int rc = {pfx}_step_impl(m, now_ms, event, args, nargs, {pfx}_discard,',
            '                              NULL, &probe, saved_buf, NULL);',
            '        *m = *saved_buf;',
            '        if (rc != FSA_OK) return rc;',
            '    }',
            '#endif',
            f'    return {pfx}_step_impl(m, now_ms, event, args, nargs, on_emit, ctx, arena, saved_buf, last_rule_out);',
            '}',
            '',
        ])

    c.extend([
        f'int {pfx}_tick_one_ws({pfx}_machine_t *m, int64_t up_to_ms, {pfx}_emit_fn on_emit, void *ctx, '
        f'fsa_arena_t *arena, {pfx}_machine_t *saved_buf, int *last_rule_out) {{',
        '    int err = FSA_OK;',
        '    if (!m || !arena || !arena->buf) return -FSA_ERR_INVALID_ARG;',
        f'    fsa_rt_ctx_t rt = {{ arena, &err, {PFX}_BYTE_CAP, NULL }};',
        '    if (last_rule_out) *last_rule_out = -1;',
        f'#if {PFX}_ATOMIC_ROLLBACK',
        '    if (!saved_buf) return -FSA_ERR_INVALID_ARG;',
        '    *saved_buf = *m;',
        '#else',
        '    (void)saved_buf;',
        '#endif',
        f'    int rc = {pfx}_advance_one(m, up_to_ms, on_emit, ctx, last_rule_out, &rt);',
        '    if (rc < 0) {',
        f'#if {PFX}_ATOMIC_ROLLBACK',
        '        *m = *saved_buf;',
        *(['        if (last_rule_out) *last_rule_out = -1;'] if model['ir_version'] == '0.7' else []),
        '#endif',
        '        return err ? -err : -FSA_ERR_INVALID_ARG;',
        '    }',
        '    return rc;',
        '}',
        '',
        '#ifndef FSA_SYSTEM_MODULE',
        f'int {pfx}_step_with_arena({pfx}_machine_t *m, int64_t now_ms, int event, '
        f'const fsa_val_t *args, int nargs, {pfx}_emit_fn on_emit, void *ctx, '
        f'fsa_arena_t *arena, int *last_rule_out) {{',
        f'#if {PFX}_ATOMIC_ROLLBACK',
        f'    {pfx}_machine_t saved_local;',
        f'    return {pfx}_step_ws(m, now_ms, event, args, nargs, on_emit, ctx, arena, &saved_local, last_rule_out);',
        '#else',
        f'    return {pfx}_step_ws(m, now_ms, event, args, nargs, on_emit, ctx, arena, NULL, last_rule_out);',
        '#endif',
        '}',
        '',
        f'int {pfx}_step({pfx}_machine_t *m, int64_t now_ms, int event, '
        f'const fsa_val_t *args, int nargs, {pfx}_emit_fn on_emit, void *ctx, int *last_rule_out) {{',
        f'    uint8_t scratch[{PFX}_STEP_SCRATCH_BYTES];',
        f'    fsa_arena_t arena = fsa_arena_make(scratch, {PFX}_STEP_SCRATCH_BYTES);',
        f'    return {pfx}_step_with_arena(m, now_ms, event, args, nargs, on_emit, ctx, &arena, last_rule_out);',
        '}',
        '',
        f'int {pfx}_tick({pfx}_machine_t *m, int64_t now_ms, {pfx}_emit_fn on_emit, void *ctx) {{',
        f'    return {pfx}_step(m, now_ms, -1, NULL, 0, on_emit, ctx, NULL);',
        '}',
        '',
        f'int {pfx}_tick_one({pfx}_machine_t *m, int64_t up_to_ms, {pfx}_emit_fn on_emit, void *ctx, int *last_rule_out) {{',
        f'    uint8_t scratch[{PFX}_STEP_SCRATCH_BYTES];',
        f'    fsa_arena_t arena = fsa_arena_make(scratch, {PFX}_STEP_SCRATCH_BYTES);',
        f'#if {PFX}_ATOMIC_ROLLBACK',
        f'    {pfx}_machine_t saved_local;',
        f'    return {pfx}_tick_one_ws(m, up_to_ms, on_emit, ctx, &arena, &saved_local, last_rule_out);',
        '#else',
        f'    return {pfx}_tick_one_ws(m, up_to_ms, on_emit, ctx, &arena, NULL, last_rule_out);',
        '#endif',
        '}',
        '#endif',
        '',
    ])

    # Emit only transitively referenced shared_helpers plus parameterized templates
    fname_to_key = {fn: k for k, fn in shared_helpers.items()}
    key_to_body = dict(shared_bodies)
    expr_call_pat = re.compile(rf'\b({re.escape(pfx)}_expr_\d+)\(m, ev, rt\)')
    tmpl_call_pat = re.compile(rf'\b({re.escape(pfx)}_tmpl_\d+)\(')

    def _full_closure(seed_text, tmpl_map):
        found_expr = set(expr_call_pat.findall(seed_text))
        found_tmpl = set(tmpl_call_pat.findall(seed_text))
        work_expr = list(found_expr)
        work_tmpl = list(found_tmpl)
        while work_expr or work_tmpl:
            while work_expr:
                cur_fn = work_expr.pop()
                if cur_fn in fname_to_key:
                    btxt = key_to_body[fname_to_key[cur_fn]]
                    for ref_fn in expr_call_pat.findall(btxt):
                        if ref_fn not in found_expr:
                            found_expr.add(ref_fn)
                            work_expr.append(ref_fn)
            while work_tmpl:
                cur_tm = work_tmpl.pop()
                if cur_tm in tmpl_map:
                    ttxt = tmpl_map[cur_tm]
                    for ref_fn in expr_call_pat.findall(ttxt):
                        if ref_fn not in found_expr:
                            found_expr.add(ref_fn)
                            work_expr.append(ref_fn)
        return found_expr, found_tmpl

    # Prune 1-caller shared_helpers bottom-up whose inlined body remains compact.
    for _pass in range(32):
        tmpl_map_cur = {
            tname: '\n'.join(cd) + '\n' + tb
            for tname, _, _, cd, tb in tmpl_defs
        }
        etmpl_text_cur = '\n'.join('\n'.join(cd) + '\n' + '\n'.join(fbs) for _, _, _, cd, fbs in etmpl_defs)
        act_blk_text_cur = '\n'.join(
            '\n'.join(uln for _, ulines in cseq for uln in ulines)
            for _, cseq in act_blk_cseqs
        )
        all_live_pre, all_tmpls_pre = _full_closure(
            '\n'.join(c[shared_insert_idx:]) + '\n' + act_blk_text_cur + '\n' + etmpl_text_cur,
            tmpl_map_cur,
        )
        ref_counts = Counter()
        for idx_line in range(shared_insert_idx, len(c)):
            for mfn in expr_call_pat.findall(c[idx_line]):
                ref_counts[mfn] += 1
        for mfn in expr_call_pat.findall(act_blk_text_cur):
            ref_counts[mfn] += 1
        for mfn in expr_call_pat.findall(etmpl_text_cur):
            ref_counts[mfn] += 1
        for tm_name in all_tmpls_pre:
            for mfn in expr_call_pat.findall(tmpl_map_cur[tm_name]):
                ref_counts[mfn] += 1
        for fn in all_live_pre:
            if fn in fname_to_key:
                for mfn in expr_call_pat.findall(key_to_body[fname_to_key[fn]]):
                    ref_counts[mfn] += 1

        one_call = {
            fn for fn in all_live_pre
            if ref_counts[fn] == 1 and fn in fname_to_key
            and len(key_to_body[fname_to_key[fn]]) <= 320
            and f'{fn}(' not in key_to_body[fname_to_key[fn]]
        }
        if not one_call:
            break
        inline_map = {
            fn: key_to_body[fname_to_key[fn]]
            for fn in one_call
            if not any(child in one_call for child in expr_call_pat.findall(key_to_body[fname_to_key[fn]]))
        }
        if not inline_map:
            inline_map = {fn: key_to_body[fname_to_key[fn]] for fn in one_call}

        def _sub_inline(txt):
            if pfx not in txt:
                return txt
            return expr_call_pat.sub(lambda mm: inline_map.get(mm.group(1), mm.group(0)), txt)

        for idx_line in range(shared_insert_idx, len(c)):
            if expr_call_pat.search(c[idx_line]):
                c[idx_line] = _sub_inline(c[idx_line])
        for bi_idx, (bfn, cseq) in enumerate(act_blk_cseqs):
            act_blk_cseqs[bi_idx] = (
                bfn,
                [(outl, tuple(_sub_inline(uln) for uln in ulines)) for outl, ulines in cseq],
            )
        for ti_idx, (tname, rtype, ptypes, cd, tb) in enumerate(tmpl_defs):
            tmpl_defs[ti_idx] = (tname, rtype, ptypes, [_sub_inline(x) for x in cd], _sub_inline(tb))
        for ei_idx, (etname, mid, ptypes, cd, fbs) in enumerate(etmpl_defs):
            etmpl_defs[ei_idx] = (etname, mid, ptypes, [_sub_inline(x) for x in cd], [_sub_inline(x) for x in fbs])
        for k_fn in list(all_live_pre):
            if k_fn not in inline_map and k_fn in fname_to_key:
                kk = fname_to_key[k_fn]
                key_to_body[kk] = _sub_inline(key_to_body[kk])

    shared_bodies = key_to_body
    # Prepare rendered helper items (local CSE inside surviving expr_N with repeated expr_K calls)
    helper_rendered = {}
    for k, fn in shared_helpers.items():
        body = shared_bodies[k]
        ex_calls = expr_call_pat.findall(body)
        cdecls = []
        if len(ex_calls) > len(set(ex_calls)):
            e_orig, ev_orig = shared_reps[k]
            cdecls, rbody = cse_expr_body(e_orig, ev_orig)
            if cdecls:
                body = rbody
        helper_rendered[fn] = (cdecls, body)

    act_blk_text = '\n'.join(
        '\n'.join(uln for _, ulines in cseq for uln in ulines)
        for _, cseq in act_blk_cseqs
    )
    inv_text = '\n'.join(c[shared_insert_idx:inv_end_idx])
    non_inv_text = '\n'.join(c[inv_end_idx:]) + '\n' + act_blk_text
    etmpl_text = '\n'.join('\n'.join(cd) + '\n' + '\n'.join(fbs) for _, _, _, cd, fbs in etmpl_defs)
    tmpl_map_final = {
        tname: '\n'.join(cd) + '\n' + tb
        for tname, _, _, cd, tb in tmpl_defs
    }
    always_live, always_tmpls = _full_closure(non_inv_text + '\n' + etmpl_text, tmpl_map_final)
    all_live_exprs, all_tmpls = _full_closure(inv_text, tmpl_map_final)
    all_live = always_live | all_live_exprs
    inv_only = all_live - always_live
    inv_only_tmpls = all_tmpls - always_tmpls

    always_scope_text = (
        non_inv_text + '\n' + etmpl_text + '\n'
        + '\n'.join(tmpl_map_final[t] for t in always_tmpls if t in tmpl_map_final) + '\n'
        + '\n'.join('\n'.join(helper_rendered[fn][0]) + '\n' + helper_rendered[fn][1] for fn in always_live if fn in helper_rendered)
    )
    inv_scope_text = (
        inv_text + '\n'
        + '\n'.join(tmpl_map_final[t] for t in inv_only_tmpls if t in tmpl_map_final) + '\n'
        + '\n'.join('\n'.join(helper_rendered[fn][0]) + '\n' + helper_rendered[fn][1] for fn in inv_only if fn in helper_rendered)
    )

    # Register-argument unused-parameter trimming passes (expr -> tmpl -> etmpl -> act_blk)
    _use_pats = {
        nm: re.compile(rf'(?<!->)(?<!\.)\b{nm}\b')
        for nm in ('m', 'ev', 'ec', 'rt')
    }
    eval_param_decl = {
        'm': f'const {pfx}_machine_t *m',
        'ev': 'const fsa_val_t *ev',
        'rt': 'const fsa_rt_ctx_t *rt',
    }
    act_param_decl = {
        'm': f'{pfx}_machine_t *m',
        'ev': 'const fsa_val_t *ev',
        'ec': f'{pfx}_emit_ctx_t *ec',
        'rt': 'const fsa_rt_ctx_t *rt',
    }

    # Per-fire scalar memoization for hot guard helpers (up to 32 uint32 bitmask slots)
    fname_to_kind = {fn: kind for (kind, _), fn in shared_helpers.items()}
    guard_memo_slots = {}
    if guard_end_idx > guard_start_idx and leaf_bucket_list:
        guard_case_texts = {}
        cur_gi = None
        cur_lines = []
        case_pat = re.compile(r'^\s*case\s+(\d+):(.*)$')
        for gln in c[guard_start_idx:guard_end_idx]:
            cm = case_pat.match(gln)
            if cm:
                if cur_gi is not None:
                    guard_case_texts[cur_gi] = '\n'.join(cur_lines)
                cur_gi = int(cm.group(1))
                cur_lines = [cm.group(2)]
            elif cur_gi is not None:
                if gln.strip().startswith('default:'):
                    guard_case_texts[cur_gi] = '\n'.join(cur_lines)
                    cur_gi = None
                    cur_lines = []
                else:
                    cur_lines.append(gln)
        if cur_gi is not None:
            guard_case_texts[cur_gi] = '\n'.join(cur_lines)

        root_weight = Counter()
        for bkt in leaf_bucket_list:
            if len(bkt) >= 2:
                for r_i in bkt:
                    root_weight[rule_guard_idx[r_i]] += 1
        if not root_weight:
            root_weight = Counter(guard_case_texts.keys())

        tmpl_call_pat_memo = re.compile(rf'\b({re.escape(pfx)}_tmpl_\d+)\(')
        memo_sub_cache = {}

        def _expand_counts(fn):
            if fn in memo_sub_cache:
                return memo_sub_cache[fn]
            res = Counter({fn: 1})
            if fn in helper_rendered:
                decls, body = helper_rendered[fn]
                fb = '\n'.join(decls) + '\n' + body
                for ch in expr_call_pat.findall(fb):
                    if ch in helper_rendered:
                        sub = _expand_counts(ch)
                        for k2, v2 in sub.items():
                            nv = res[k2] + v2
                            res[k2] = nv if nv < 100000 else 100000
            memo_sub_cache[fn] = res
            return res

        expanded_calls = Counter()
        dag_in_deg = Counter()
        visited_dag = set()

        def _walk_dag(fn):
            if fn in visited_dag:
                return
            visited_dag.add(fn)
            if fn not in helper_rendered:
                return
            decls, body = helper_rendered[fn]
            fb = '\n'.join(decls) + '\n' + body
            for ch in expr_call_pat.findall(fb):
                if ch in helper_rendered:
                    dag_in_deg[ch] += 1
                    _walk_dag(ch)

        for gi, w in root_weight.items():
            gtxt = guard_case_texts.get(gi, '')
            direct_calls = list(expr_call_pat.findall(gtxt))
            for tn in tmpl_call_pat_memo.findall(gtxt):
                if tn in tmpl_map_final:
                    direct_calls.extend(expr_call_pat.findall(tmpl_map_final[tn]))
            for ch in direct_calls:
                if ch in helper_rendered:
                    dag_in_deg[ch] += 1
                    _walk_dag(ch)
                    sub = _expand_counts(ch)
                    for k2, v2 in sub.items():
                        nv = expanded_calls[k2] + w * v2
                        expanded_calls[k2] = nv if nv < 100000 else 100000

        cand_memo = []
        for fn, ecnt in expanded_calls.items():
            if fn not in always_live or fn not in helper_rendered:
                continue
            if fname_to_kind.get(fn) not in ('int', 'int64_t'):
                continue
            if ecnt < 2:
                continue
            decls, body = helper_rendered[fn]
            fb = '\n'.join(decls) + '\n' + body
            if ('_expr_' in fb or 'fsa_rt_' in fb or 'fsa_seq_' in fb
                    or 'fsa_checksum' in fb or len(body) >= 35):
                cand_memo.append(fn)
        cand_memo.sort(key=lambda fn: (-expanded_calls[fn], -dag_in_deg[fn], fn))
        guard_memo_slots = {fn: idx for idx, fn in enumerate(cand_memo[:32])}

    # Pass A: transitive unused-parameter trimming for live expr_N helpers
    expr_used = {}
    expr_edges = {}
    for fn in all_live:
        if fn not in helper_rendered:
            continue
        decls, body = helper_rendered[fn]
        full_b = '\n'.join(decls) + '\n' + body
        masked = expr_call_pat.sub('', full_b)
        used_set = {nm for nm in ('m', 'ev', 'rt') if _use_pats[nm].search(masked)}
        if fn in guard_memo_slots:
            used_set.add('rt')
        expr_used[fn] = used_set
        expr_edges[fn] = [ch for ch in expr_call_pat.findall(full_b) if ch in helper_rendered]
    changed = True
    while changed:
        changed = False
        for fn, edges in expr_edges.items():
            u = expr_used[fn]
            for ch in edges:
                ch_u = expr_used.get(ch)
                if ch_u and not ch_u.issubset(u):
                    u |= ch_u
                    changed = True
    expr_args = {
        fn: [nm for nm in ('m', 'ev', 'rt') if nm in u]
        for fn, u in expr_used.items()
    }

    def _rewrite_expr_calls(txt):
        if pfx not in txt:
            return txt
        return expr_call_pat.sub(
            lambda mm: f'{mm.group(1)}({", ".join(expr_args[mm.group(1)])})' if mm.group(1) in expr_args else mm.group(0),
            txt,
        )

    for idx_line in range(shared_insert_idx, len(c)):
        if expr_call_pat.search(c[idx_line]):
            c[idx_line] = _rewrite_expr_calls(c[idx_line])
    for fn in list(expr_args):
        decls, body = helper_rendered[fn]
        helper_rendered[fn] = ([_rewrite_expr_calls(d) for d in decls], _rewrite_expr_calls(body))
    for ti_idx, (tname, rtype, ptypes, cd, tb) in enumerate(tmpl_defs):
        tmpl_defs[ti_idx] = (tname, rtype, ptypes, [_rewrite_expr_calls(x) for x in cd], _rewrite_expr_calls(tb))
    for ei_idx, (etname, mid, ptypes, cd, fbs) in enumerate(etmpl_defs):
        etmpl_defs[ei_idx] = (etname, mid, ptypes, [_rewrite_expr_calls(x) for x in cd], [_rewrite_expr_calls(x) for x in fbs])
    for bi_idx, (bfn, cseq) in enumerate(act_blk_cseqs):
        act_blk_cseqs[bi_idx] = (
            bfn,
            [(outl, tuple(_rewrite_expr_calls(uln) for uln in ulines)) for outl, ulines in cseq],
        )

    # Pass B: unused-parameter trimming for live tmpl_N templates
    tmpl_used_args = {}
    for tname, _, _, cd, tb in tmpl_defs:
        if tname not in always_tmpls and tname not in inv_only_tmpls:
            continue
        t_full = '\n'.join(cd) + '\n' + tb
        t_args = [nm for nm in ('m', 'ev', 'rt') if _use_pats[nm].search(t_full)]
        tmpl_used_args[tname] = t_args
    if tmpl_used_args:
        t_trim_pat = re.compile(rf'\b({re.escape(pfx)}_tmpl_\d+)\(m, ev, rt(\s*,\s*)?')

        def _rewrite_tmpl_calls(txt):
            if pfx not in txt:
                return txt
            def _rep(mm):
                tn = mm.group(1)
                if tn not in tmpl_used_args:
                    return mm.group(0)
                ua = tmpl_used_args[tn]
                if mm.group(2):
                    return f'{tn}({", ".join(ua) + ", " if ua else ""}'
                return f'{tn}({", ".join(ua)}'
            return t_trim_pat.sub(_rep, txt)

        for idx_line in range(shared_insert_idx, len(c)):
            if t_trim_pat.search(c[idx_line]):
                c[idx_line] = _rewrite_tmpl_calls(c[idx_line])
        for bi_idx, (bfn, cseq) in enumerate(act_blk_cseqs):
            act_blk_cseqs[bi_idx] = (
                bfn,
                [(outl, tuple(_rewrite_tmpl_calls(uln) for uln in ulines)) for outl, ulines in cseq],
            )

    # Pass C: unused-parameter trimming (m, ev) for etmpl_N helpers (ec always passed)
    etmpl_used_mev = {}
    for etname, _, _, cd, fbs in etmpl_defs:
        et_full = '\n'.join(cd) + '\n' + '\n'.join(fbs)
        etmpl_used_mev[etname] = [nm for nm in ('m', 'ev') if _use_pats[nm].search(et_full)]
    if etmpl_used_mev:
        et_trim_pat = re.compile(rf'\b({re.escape(pfx)}_etmpl_\d+)\(m, ev, ec\b')

        def _rewrite_etmpl_calls(txt):
            if pfx not in txt:
                return txt
            return et_trim_pat.sub(
                lambda mm: f'{mm.group(1)}({", ".join(etmpl_used_mev[mm.group(1)] + ["ec"])}'
                if mm.group(1) in etmpl_used_mev else mm.group(0),
                txt,
            )

        for idx_line in range(shared_insert_idx, len(c)):
            if et_trim_pat.search(c[idx_line]):
                c[idx_line] = _rewrite_etmpl_calls(c[idx_line])
        for bi_idx, (bfn, cseq) in enumerate(act_blk_cseqs):
            act_blk_cseqs[bi_idx] = (
                bfn,
                [(outl, tuple(_rewrite_etmpl_calls(uln) for uln in ulines)) for outl, ulines in cseq],
            )

    # Pass D: transitive unused-parameter trimming for act_blk_N helpers
    blk_cand = ('m', 'ev', 'ec', 'rt') if max_emits > 0 else ('m', 'ev', 'rt')
    blk_call_pat = re.compile(rf'\b({re.escape(pfx)}_act_blk_\d+)\(' + ', '.join(blk_cand) + r'\)')
    blk_used = {}
    blk_edges = {}
    for bfn, cseq in act_blk_cseqs:
        b_full = '\n'.join(uln for _, ulines in cseq for uln in ulines)
        masked = blk_call_pat.sub('', b_full)
        blk_used[bfn] = {nm for nm in blk_cand if _use_pats[nm].search(masked)}
        blk_edges[bfn] = blk_call_pat.findall(b_full)
    changed = True
    while changed:
        changed = False
        for bfn, edges in blk_edges.items():
            u = blk_used[bfn]
            for ch in edges:
                ch_u = blk_used.get(ch)
                if ch_u and not ch_u.issubset(u):
                    u |= ch_u
                    changed = True
    blk_args = {
        bfn: [nm for nm in blk_cand if nm in u]
        for bfn, u in blk_used.items()
    }
    if blk_args:
        def _rewrite_blk_calls(txt):
            if pfx not in txt:
                return txt
            return blk_call_pat.sub(
                lambda mm: f'{mm.group(1)}({", ".join(blk_args[mm.group(1)])})' if mm.group(1) in blk_args else mm.group(0),
                txt,
            )

        for idx_line in range(shared_insert_idx, len(c)):
            if blk_call_pat.search(c[idx_line]):
                c[idx_line] = _rewrite_blk_calls(c[idx_line])
        for bi_idx, (bfn, cseq) in enumerate(act_blk_cseqs):
            act_blk_cseqs[bi_idx] = (
                bfn,
                [(outl, tuple(_rewrite_blk_calls(uln) for uln in ulines)) for outl, ulines in cseq],
            )

    bvar_helper_lines = []
    if nb > 0:
        bvar_sym = f'{pfx}_bvar('
        bvar_always = bvar_sym in always_scope_text
        bvar_inv = (not bvar_always) and (bvar_sym in inv_scope_text)
        assign_sym = f'{pfx}_assign_bvar('
        assign_used = (assign_sym in non_inv_text)

        if bvar_always:
            bvar_helper_lines.extend([
                f'static fsa_slice_t {pfx}_bvar(const {pfx}_machine_t *m, int bi) {{',
                f'    return fsa_slice_make({pfx}_bvar_cptr(m, bi), m->blen[bi]);',
                '}',
            ])
        elif bvar_inv:
            bvar_helper_lines.extend([
                f'#if {PFX}_CHECK_INVARIANTS || !defined(FSA_SYSTEM_MODULE)',
                f'static fsa_slice_t {pfx}_bvar(const {pfx}_machine_t *m, int bi) {{',
                f'    return fsa_slice_make({pfx}_bvar_cptr(m, bi), m->blen[bi]);',
                '}',
                '#endif',
            ])
        if assign_used:
            bvar_helper_lines.extend([
                f'static void {pfx}_assign_bvar(const fsa_rt_ctx_t *rt, {pfx}_machine_t *m, int bi, fsa_slice_t src) {{',
                f'    fsa_rt_assign(rt, {pfx}_bvar_ptr(m, bi), &m->blen[bi], {pfx}_bvar_cap(bi), src);',
                '}',
            ])

    lit_lines = []
    if byte_lit_order:
        lit_pat = re.compile(rf'\b{re.escape(pfx)}_lit_\d+\b')
        lit_always = set(lit_pat.findall(always_scope_text))
        lit_inv = set(lit_pat.findall(inv_scope_text)) - lit_always
        for sym, vals in byte_lit_order:
            if sym in lit_always:
                raw = ', '.join(str(b) for b in vals)
                lit_lines.append(f'static const uint8_t {sym}[{len(vals)}] = {{ {raw} }};')
        inv_lits = [(sym, vals) for sym, vals in byte_lit_order if sym in lit_inv]
        if inv_lits:
            lit_lines.append(f'#if {PFX}_CHECK_INVARIANTS || !defined(FSA_SYSTEM_MODULE)')
            for sym, vals in inv_lits:
                raw = ', '.join(str(b) for b in vals)
                lit_lines.append(f'static const uint8_t {sym}[{len(vals)}] = {{ {raw} }};')
            lit_lines.append('#endif')

    helper_lines = lit_lines + bvar_helper_lines
    helper_lines.append(f'#define {PFX}_GUARD_MEMO_COUNT {len(guard_memo_slots)}')
    live_helper_count = 0

    def _emit_helper_item(kind, fname):
        decls, body = helper_rendered[fname]
        ua = expr_args.get(fname, ['m', 'ev', 'rt'])
        pdecls = ', '.join(eval_param_decl[nm] for nm in ua) if ua else 'void'
        helper_lines.append(f'static {kind} {fname}({pdecls}) {{')
        if fname in guard_memo_slots:
            slot = guard_memo_slots[fname]
            helper_lines.append(
                f'    if (rt->memo && (rt->memo->valid & (UINT32_C(1) << {slot}U))) '
                f'return ({kind})rt->memo->vals[{slot}U];'
            )
            helper_lines.extend(decls)
            helper_lines.append(f'    {kind} _mv = {body};')
            helper_lines.append(
                f'    if (rt->memo && !*rt->err) {{ '
                f'rt->memo->vals[{slot}U] = (int64_t)_mv; '
                f'rt->memo->valid |= (UINT32_C(1) << {slot}U); }}'
            )
            helper_lines.append('    return _mv;')
        else:
            helper_lines.extend(decls)
            helper_lines.append(f'    return {body};')
        helper_lines.append('}')

    for (kind, srep), fname in shared_helpers.items():
        if fname in always_live:
            live_helper_count += 1
            _emit_helper_item(kind, fname)
    if inv_only:
        helper_lines.append(f'#if {PFX}_CHECK_INVARIANTS || !defined(FSA_SYSTEM_MODULE)')
        for (kind, srep), fname in shared_helpers.items():
            if fname in inv_only:
                live_helper_count += 1
                _emit_helper_item(kind, fname)
        helper_lines.append('#endif')

    live_tmpl_count = 0
    for tname, rtype, ptypes, cse_decls, tbody in tmpl_defs:
        if tname not in always_tmpls and tname not in inv_only_tmpls:
            continue
        live_tmpl_count += 1
        ua = tmpl_used_args[tname]
        tparams = [eval_param_decl[nm] for nm in ua] + [f'{pt} _p{pid}' for pid, pt in enumerate(ptypes)]
        tp_str = ', '.join(tparams) if tparams else 'void'
        helper_lines.append(f'static {rtype} {tname}({tp_str}) {{')
        if ptypes:
            helper_lines.append('    ' + ' '.join(f'(void)_p{pid};' for pid in range(len(ptypes))))
        helper_lines.extend(cse_decls)
        helper_lines.append(f'    return {tbody};')
        helper_lines.append('}')

    etmpl_lines = []
    for etname, mid, ptypes, cse_decls, fbodies in etmpl_defs:
        msg_name = messages[mid]
        mfields = model['messages'][msg_name]['fields']
        hname = push_msg_helpers[msg_name]
        umev = etmpl_used_mev[etname]
        eparams = [eval_param_decl[nm] for nm in umev] + [f'{pfx}_emit_ctx_t *ec'] + [f'{pt} _p{pid}' for pid, pt in enumerate(ptypes)]
        etmpl_lines.append(f'static void {etname}({", ".join(eparams)}) {{')
        etmpl_lines.append('    const fsa_rt_ctx_t *rt = ec->rt;')
        if ptypes:
            etmpl_lines.append('    (void)rt; ' + ' '.join(f'(void)_p{pid};' for pid in range(len(ptypes))))
        else:
            etmpl_lines.append('    (void)rt;')
        etmpl_lines.append('    if (*rt->err) return;')
        etmpl_lines.extend(cse_decls)
        call_args = ['ec']
        for j, ((_, fkind), fb) in enumerate(zip(mfields.items(), fbodies)):
            if fkind == 'bytes':
                etmpl_lines.append(f'    fsa_slice_t _ef{j} = {fb};')
            elif fkind == 'bool':
                etmpl_lines.append(f'    int _ef{j} = (int)({fb});')
            elif fkind == 'seq32':
                etmpl_lines.append(f'    uint32_t _ef{j} = (uint32_t)({fb});')
            else:
                etmpl_lines.append(f'    int64_t _ef{j} = {fb};')
            call_args.append(f'_ef{j}')
        etmpl_lines.append(f'    {hname}({", ".join(call_args)});')
        etmpl_lines.append('}')

    act_blk_lines = []
    for bfn, cseq in act_blk_cseqs:
        ua = blk_args[bfn]
        bp_str = ', '.join(act_param_decl[nm] for nm in ua) if ua else 'void'
        act_blk_lines.append(f'static void {bfn}({bp_str}) {{')
        for _, ulines in cseq:
            act_blk_lines.extend(ulines)
        act_blk_lines.append('}')
        act_blk_lines.append('')

    # Insert deferred sections in strictly descending index order so earlier indices stay valid.
    if act_blk_lines:
        c[act_blk_insert_idx:act_blk_insert_idx] = act_blk_lines
    if etmpl_lines:
        c[etmpl_insert_idx:etmpl_insert_idx] = etmpl_lines
    if helper_lines:
        helper_lines.append('')
        c[shared_insert_idx:shared_insert_idx] = helper_lines

    meta = {
        'backend': BACKEND_NAME,
        'protocol': model['protocol'],
        'prefix': pfx,
        'byte_cap': byte_cap,
        'arena_cap': arena_cap,
        'fast_dispatch': bool(fast_dispatch),
        'debug_names': bool(debug_names),
        'has_text_events': bool(has_text),
        'states': len(states),
        'scalar_vars': nsv,
        'byte_vars': nb,
        'byte_var_caps': {n: bvar_caps[i] for i, n in enumerate(byte_vars)} if packed_bpool else None,
        'byte_pool_bytes': bpool_bytes if packed_bpool else nb * byte_cap,
        'timers': nt,
        'rules': len(model['transitions']),
        'shared_helpers': live_helper_count + live_tmpl_count,
        'decision_tree_switches': sum(
            1 for k, r in buckets_se.items()
            if _partition_rules(r, constraints_by_rule, set())[0] == 'switch'
        ),
        'proof_elided_ops': len(elision_log),
        'elisions': list(elision_log.values()),
    }
    return '\n'.join(h), '\n'.join(c), meta


def generate_lib(model_file, out, *, prefix='fsa_proto', byte_cap=DEFAULT_BYTE_CAP,
                 arena_cap=DEFAULT_ARENA_CAP, fast_dispatch=False, debug_names=False,
                 byte_var_caps=None, config_header=None):
    """Generate `<prefix>.h`, `<prefix>.c`, `fsa_lib_runtime.h`, and `generation.json`."""
    model_file = Path(model_file).resolve()
    out = Path(out).resolve()
    if out.exists():
        raise ValueError('Fresh output directory required')
    paths = model_files(model_file) + [evidence.ROOT / n for n in evidence.NATIVE]
    inputs = {str(p): _sha256(p) for p in paths}
    m = load(model_file)
    h_text, c_text, meta = render(
        m, prefix=prefix, byte_cap=byte_cap, arena_cap=arena_cap,
        fast_dispatch=fast_dispatch, debug_names=debug_names,
        byte_var_caps=byte_var_caps, config_header=config_header,
    )
    if any(_sha256(p) != digest for p, digest in inputs.items()):
        raise ValueError('Input changed during codegen-lib')
    out.mkdir(parents=True)
    rt_bytes = (HERE / 'codegen_lib_runtime.h').read_bytes()
    (out / 'fsa_lib_runtime.h').write_bytes(rt_bytes)
    (out / f'{meta["prefix"]}.h').write_text(h_text, encoding='utf-8')
    (out / f'{meta["prefix"]}.c').write_text(c_text, encoding='utf-8')
    result = {
        'schema': 'fsa-codegen-lib-v1',
        'model_file': str(model_file),
        'model_semantic_sha256': model_hash(m),
        'model_ordered_sha256': evidence.ordered_hash(m),
        'generation_input_sha256': evidence.identity('fsa-lib-inputs-v1', {
            'ordered_model': evidence.ordered_hash(m),
            'dependencies': {n: inputs[str(evidence.ROOT / n)] for n in evidence.NATIVE},
            'options': [prefix, byte_cap, arena_cap, fast_dispatch, debug_names, byte_var_caps, config_header],
        }),
        'inputs': inputs,
        'outputs': {
            'fsa_lib_runtime.h': _sha256(out / 'fsa_lib_runtime.h'),
            f'{meta["prefix"]}.h': _sha256(out / f'{meta["prefix"]}.h'),
            f'{meta["prefix"]}.c': _sha256(out / f'{meta["prefix"]}.c'),
        },
        **meta,
    }
    (out / 'generation.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    return result


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('model', type=Path)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--prefix', default='fsa_proto')
    p.add_argument('--byte-cap', type=int, default=DEFAULT_BYTE_CAP)
    p.add_argument('--arena-cap', type=int, default=DEFAULT_ARENA_CAP)
    grp = p.add_mutually_exclusive_group()
    grp.add_argument('--fast-dispatch', action='store_true')
    grp.add_argument('--strict-dispatch', action='store_true')
    p.add_argument('--debug-names', action='store_true')
    a = p.parse_args(argv)
    try:
        res = generate_lib(
            a.model, a.out, prefix=a.prefix, byte_cap=a.byte_cap,
            arena_cap=a.arena_cap, fast_dispatch=a.fast_dispatch, debug_names=a.debug_names,
        )
        print(json.dumps(res))
        return 0
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        print(json.dumps({'status': 'rejected', 'reason': str(exc)}), file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
