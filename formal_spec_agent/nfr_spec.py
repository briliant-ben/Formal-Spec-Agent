"""Target-platform NFR & Resource Contract (`fsa-nfr-v1`) parser and Stage 1 Param-Bounds gate."""
from __future__ import annotations

import json
from pathlib import Path
import re
from typing import Any

from protocol_lab.ir import evaluate, load

NFR_SCHEMA = 'fsa-nfr-v1'


def resolve_recipe_path(nfr_path: Path, recipe_rel: str) -> tuple[Path, Path]:
    """Resolve `system_recipe` relative to the ancestor repo root containing it."""
    nfr_dir = nfr_path.resolve().parent
    rel = Path(recipe_rel)
    if rel.is_absolute():
        if not rel.is_file():
            raise ValueError(f'System recipe not found: {rel}')
        return rel, rel.parent
    cur = nfr_dir
    for _ in range(8):
        cand = cur / rel
        if cand.is_file():
            return cand.resolve(), cur.resolve()
        if cur.parent == cur:
            break
        cur = cur.parent
    raise ValueError(f'Could not resolve system_recipe {recipe_rel!r} from {nfr_path}')


def _flatten_and(expr: Any) -> list[Any]:
    if isinstance(expr, dict) and expr.get('op') == 'and':
        return _flatten_and(expr['args'][0]) + _flatten_and(expr['args'][1])
    return [expr]


def _const_int(expr: Any) -> int | None:
    if type(expr) is int:
        return expr
    return None


def _is_bytes_len_var(expr: Any) -> str | None:
    if isinstance(expr, dict) and expr.get('op') == 'bytes_len':
        arg = expr['args'][0]
        if isinstance(arg, dict) and set(arg) == {'var'}:
            return arg['var']
    return None


def extract_model_bounds(model: dict) -> dict[str, dict[str, Any]]:
    """Extract integer bounds and byte-length bounds proved by conjunctive IR invariants."""
    int_bounds: dict[str, dict[str, Any]] = {}
    byte_len_bounds: dict[str, dict[str, Any]] = {}

    def _rec_int(var: str, lo: int | None, hi: int | None, inv_id: str) -> None:
        entry = int_bounds.setdefault(var, {'lo': None, 'hi': None, 'invariants': []})
        if lo is not None:
            entry['lo'] = lo if entry['lo'] is None else max(entry['lo'], lo)
        if hi is not None:
            entry['hi'] = hi if entry['hi'] is None else min(entry['hi'], hi)
        if inv_id not in entry['invariants']:
            entry['invariants'].append(inv_id)

    def _rec_blen(
        var: str,
        bmin: int | None,
        bmax: int | None,
        param_max: str | None,
        inv_id: str,
    ) -> None:
        entry = byte_len_bounds.setdefault(
            var, {'min': None, 'max': None, 'param_max': [], 'invariants': []}
        )
        if bmin is not None:
            entry['min'] = bmin if entry['min'] is None else max(entry['min'], bmin)
        if bmax is not None:
            entry['max'] = bmax if entry['max'] is None else min(entry['max'], bmax)
        if param_max and param_max not in entry['param_max']:
            entry['param_max'].append(param_max)
        if inv_id not in entry['invariants']:
            entry['invariants'].append(inv_id)

    for inv in model.get('invariants', []):
        inv_id = inv['id']
        for clause in _flatten_and(inv['assert']):
            if not (isinstance(clause, dict) and 'op' in clause and len(clause['args']) == 2):
                continue
            op = clause['op']
            a, b = clause['args']
            if op not in ('ge', 'le', 'eq'):
                continue

            # Integer variable bounds: ge(v, C), le(v, C), eq(v, C), plus reversed literal order
            va = a['var'] if isinstance(a, dict) and set(a) == {'var'} else None
            vb = b['var'] if isinstance(b, dict) and set(b) == {'var'} else None
            ca = _const_int(a)
            cb = _const_int(b)
            if va and cb is not None:
                if op == 'ge':
                    _rec_int(va, cb, None, inv_id)
                elif op == 'le':
                    _rec_int(va, None, cb, inv_id)
                else:
                    _rec_int(va, cb, cb, inv_id)
            elif ca is not None and vb:
                if op == 'le':
                    _rec_int(vb, ca, None, inv_id)
                elif op == 'ge':
                    _rec_int(vb, None, ca, inv_id)
                else:
                    _rec_int(vb, ca, ca, inv_id)

            # Byte length bounds: bytes_len(v) <= C, == C, >= C, or <= var(param)
            bla = _is_bytes_len_var(a)
            blb = _is_bytes_len_var(b)
            if bla and cb is not None:
                if op == 'le':
                    _rec_blen(bla, None, cb, None, inv_id)
                elif op == 'ge':
                    _rec_blen(bla, cb, None, None, inv_id)
                else:
                    _rec_blen(bla, cb, cb, None, inv_id)
            elif ca is not None and blb:
                if op == 'ge':
                    _rec_blen(blb, None, ca, None, inv_id)
                elif op == 'le':
                    _rec_blen(blb, ca, None, None, inv_id)
                else:
                    _rec_blen(blb, ca, ca, None, inv_id)
            elif bla and vb and op in ('le', 'eq'):
                _rec_blen(bla, None, None, vb, inv_id)

    return {'int_bounds': int_bounds, 'byte_len_bounds': byte_len_bounds}


def load_nfr_spec(nfr_path: Path) -> tuple[dict, Path, Path, dict]:
    """Load and validate an `fsa-nfr-v1` file plus its referenced system recipe."""
    nfr_path = Path(nfr_path).resolve()
    nfr = json.loads(nfr_path.read_text(encoding='utf-8'))
    if not isinstance(nfr, dict) or nfr.get('schema') != NFR_SCHEMA:
        raise ValueError(f'Expected NFR schema {NFR_SCHEMA!r} in {nfr_path}')
    for req in ('profile', 'target', 'system_recipe', 'codegen_controls', 'static_contracts'):
        if req not in nfr:
            raise ValueError(f'Missing required NFR section {req!r} in {nfr_path}')

    recipe_path, repo_root = resolve_recipe_path(nfr_path, nfr['system_recipe'])
    recipe = json.loads(recipe_path.read_text(encoding='utf-8'))
    return nfr, recipe_path, repo_root, recipe


def load_effective_modules(recipe: dict, recipe_dir: Path, nfr: dict) -> tuple[dict, list[str], dict]:
    """Load system modules and apply any `codegen_controls` overrides from `nfr`."""
    controls = nfr.get('codegen_controls', {})
    mod_overrides = controls.get('module_overrides', {})
    bus_overrides = controls.get('bus_overrides', {})
    byte_cap_default = int(recipe.get('byte_cap_default', 2048))

    modules = {}
    mod_order = []
    for mid, cfg in recipe['modules'].items():
        ovr = mod_overrides.get(mid, {})
        enabled = ovr.get('enabled', True)
        model_path = (recipe_dir / cfg['model']).resolve()
        model = load(model_path)
        bcap = int(ovr.get('byte_cap', cfg.get('byte_cap', byte_cap_default)))
        acap = int(ovr.get('arena_cap', cfg.get('arena_cap', max(8192, bcap * 4))))
        caps = dict(cfg.get('byte_var_caps') or {})
        if ovr.get('byte_var_caps'):
            for k, v in ovr['byte_var_caps'].items():
                caps[k] = int(v)
        modules[mid] = {
            'id': mid,
            'model_rel': cfg['model'],
            'model_path': model_path,
            'model': model,
            'prefix': cfg.get('prefix', f'fsa_{mid}'),
            'optional': bool(cfg.get('optional', False)),
            'enabled': bool(enabled),
            'capacity': int(ovr.get('capacity', cfg.get('capacity', 1))),
            'byte_cap': bcap,
            'arena_cap': acap,
            'byte_var_caps': caps,
            'bounds': extract_model_bounds(model),
        }
        mod_order.append(mid)

    max_arena = max((m['arena_cap'] for m in modules.values() if m['enabled']), default=1024)
    bus_cfg = {
        'bus_queue_cap': int(bus_overrides.get('bus_queue_cap', recipe.get('bus_queue_cap', 32))),
        'bus_byte_cap': int(bus_overrides.get('bus_byte_cap', recipe.get('bus_byte_cap', 8192))),
        'bus_pool_bytes': int(bus_overrides.get('bus_pool_bytes', recipe.get('bus_pool_bytes', 32768))),
        'shared_arena_cap': int(bus_overrides.get('shared_arena_cap', max_arena)),
    }
    return modules, mod_order, bus_cfg


def _parse_c_macros(header_path: Path, profile_macro: str | None) -> dict[str, int]:
    """Parse numeric `#define NAME VAL` entries, scoped to `#ifdef profile_macro` if set."""
    if not header_path.is_file():
        return {}
    lines = header_path.read_text(encoding='utf-8').splitlines()
    macros: dict[str, int] = {}
    depth = 0
    in_profile = profile_macro is None
    profile_depth = 0
    for raw in lines:
        ln = raw.strip()
        if ln.startswith('#ifdef ') or ln.startswith('#if '):
            depth += 1
            if profile_macro and ln == f'#ifdef {profile_macro}':
                in_profile = True
                profile_depth = depth
        elif ln.startswith('#endif'):
            if profile_macro and in_profile and depth == profile_depth:
                in_profile = False
            if depth > 0:
                depth -= 1
        elif in_profile and ln.startswith('#define '):
            m = re.match(r'^#define\s+([A-Z0-9_]+)\s+(\d+)[Uu]?$', ln)
            if m:
                macros[m.group(1)] = int(m.group(2))
    return macros


def check_stage1_params(
    nfr: dict, modules: dict, recipe: dict, repo_root: Path, bus_cfg: dict
) -> dict:
    """Stage 1 Relay: verify all NFR `params` fall inside Lean-proven bounds & header sync."""
    checked = []
    errors = []

    for fq_param, raw_val in sorted(nfr.get('params', {}).items()):
        if '.' not in fq_param:
            errors.append(f'Param {fq_param!r} must use "<module>.<var>" format')
            continue
        mid, vname = fq_param.split('.', 1)
        if mid not in modules:
            errors.append(f'Param {fq_param!r} references unknown module {mid!r}')
            continue
        mp = modules[mid]
        vspec = mp['model']['variables'].get(vname)
        if not vspec or vspec['type'] != 'int':
            errors.append(f'Param {fq_param!r} is not an int variable in {mid}')
            continue
        if type(raw_val) is not int:
            errors.append(f'Param {fq_param!r} value must be int, got {raw_val!r}')
            continue
        b = mp['bounds']['int_bounds'].get(vname)
        if not b or (b['lo'] is None and b['hi'] is None):
            errors.append(
                f'Param {fq_param!r} has no Lean-proven interval invariant in {mid}'
            )
            continue
        if b['lo'] is not None and raw_val < b['lo']:
            errors.append(
                f'Param {fq_param!r}={raw_val} < proven minimum {b["lo"]} ({b["invariants"]})'
            )
            continue
        if b['hi'] is not None and raw_val > b['hi']:
            errors.append(
                f'Param {fq_param!r}={raw_val} > proven maximum {b["hi"]} ({b["invariants"]})'
            )
            continue
        checked.append({
            'param': fq_param,
            'value': raw_val,
            'proven_lo': b['lo'],
            'proven_hi': b['hi'],
            'invariants': b['invariants'],
        })

    # Optional config_header synchronization check for Tiny / profile-macro overrides
    controls = nfr.get('codegen_controls', {})
    cfg_hdr_rel = controls.get('config_header') or (
        f'code/include/{recipe["config_header"]}' if recipe.get('config_header') else None
    )
    profile_macro = controls.get('profile_macro')
    header_sync = []
    if cfg_hdr_rel and profile_macro:
        hdr_path = (repo_root / cfg_hdr_rel).resolve()
        macros = _parse_c_macros(hdr_path, profile_macro)
        sys_pfx = recipe.get('system_name', 'fsa_system').upper()
        for mid, ovr in controls.get('module_overrides', {}).items():
            if mid not in modules:
                continue
            mp = modules[mid]
            if 'enabled' in ovr and mp['optional']:
                mac = f'{sys_pfx}_ENABLE_{mid.upper()}'
                want = 1 if ovr['enabled'] else 0
                if mac in macros and macros[mac] != want:
                    errors.append(f'{cfg_hdr_rel}: {mac}={macros[mac]} != NFR enabled={want}')
                header_sync.append({'macro': mac, 'expected': want, 'header': macros.get(mac)})
            if 'capacity' in ovr:
                mac = f'{sys_pfx}_CAP_{mid.upper()}'
                if mac in macros and macros[mac] != int(ovr['capacity']):
                    errors.append(
                        f'{cfg_hdr_rel}: {mac}={macros[mac]} != NFR capacity={ovr["capacity"]}'
                    )
                header_sync.append(
                    {'macro': mac, 'expected': int(ovr['capacity']), 'header': macros.get(mac)}
                )
            for bvar, bcap in ovr.get('byte_var_caps', {}).items():
                mac = f'{mp["prefix"].upper()}_BVAR_{bvar.upper()}_CAP'
                if mac in macros and macros[mac] != int(bcap):
                    errors.append(f'{cfg_hdr_rel}: {mac}={macros[mac]} != NFR cap={bcap}')
                header_sync.append({'macro': mac, 'expected': int(bcap), 'header': macros.get(mac)})
        for key, mac_suf in (
            ('bus_queue_cap', 'BUS_QUEUE_CAP'),
            ('bus_pool_bytes', 'BUS_POOL_BYTES'),
            ('shared_arena_cap', 'SHARED_ARENA_CAP'),
        ):
            mac = f'{sys_pfx}_{mac_suf}'
            if key in controls.get('bus_overrides', {}) and mac in macros:
                if macros[mac] != bus_cfg[key]:
                    errors.append(f'{cfg_hdr_rel}: {mac}={macros[mac]} != NFR {bus_cfg[key]}')
                header_sync.append({'macro': mac, 'expected': bus_cfg[key], 'header': macros.get(mac)})

    return {
        'stage': 'stage1_param_bounds',
        'status': 'pass' if not errors else 'fail',
        'params_checked': len(checked),
        'params': checked,
        'header_sync': header_sync,
        'errors': errors,
    }
