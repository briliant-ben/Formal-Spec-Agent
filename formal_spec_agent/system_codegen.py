"""Declarative multi-module C99 system composer (`fsa-system-v1`) on top of c99-lib-v1."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

from protocol_lab.codegen import Unsupported, integer
from protocol_lab.ir import load

from . import codegen_lib
from .interfaces import check_interfaces
from .lean_bounds_cert import cert_var_bounds_for_module, verify_bounds_cert

HERE = Path(__file__).resolve().parent
SCHEMA = 'fsa-system-v1'


def _sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _sanitize_ident(text: str, upper: bool = False) -> str:
    ident = re.sub(r'[^A-Za-z0-9]+', '_', text).strip('_')
    if not ident:
        ident = 'x'
    if ident[0].isdigit():
        ident = 'm_' + ident
    return ident.upper() if upper else ident.lower()


def _load_modules(recipe: dict, recipe_dir: Path, byte_cap_default: int):
    modules = {}
    order = []
    raw_mods = recipe.get('modules', {})
    if type(raw_mods) is not dict or not raw_mods:
        raise ValueError('fsa-system-v1 requires non-empty modules mapping')
    for mid, cfg in raw_mods.items():
        if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', mid):
            raise ValueError(f'Invalid module id: {mid}')
        mpath = (recipe_dir / cfg['model']).resolve()
        if not mpath.is_file():
            raise ValueError(f'Missing module model: {mpath}')
        actual_sha = _sha256(mpath)
        if 'sha256' in cfg and cfg['sha256'] != actual_sha:
            raise ValueError(f'Module {mid} sha256 mismatch')
        model = load(mpath)
        prefix = cfg.get('prefix', f'fsa_{mid}')
        cap = int(cfg.get('capacity', 1))
        if cap < 1:
            raise ValueError(f'Module {mid} capacity must be >= 1')
        bcap = int(cfg.get('byte_cap', byte_cap_default))
        acap = int(cfg.get('arena_cap', max(8192, bcap * 4)))
        free_state = cfg.get('free_state')
        if free_state is not None and free_state not in model['states']:
            raise ValueError(f'Module {mid} unknown free_state {free_state}')
        states = list(model['states'])
        events = list(model['events'])
        messages = list(model['messages'])
        scalar_vars = [n for n, v in model['variables'].items() if v['type'] != 'bytes']
        byte_vars = [n for n, v in model['variables'].items() if v['type'] == 'bytes']
        raw_bvc = cfg.get('byte_var_caps')
        bvc = None
        if raw_bvc is not None:
            if not isinstance(raw_bvc, dict):
                raise ValueError(f'Module {mid} byte_var_caps must be an object')
            bvc = {}
            for vn, vc in raw_bvc.items():
                if vn not in byte_vars:
                    raise ValueError(f'Module {mid} unknown byte var in byte_var_caps: {vn}')
                vc_i = int(vc)
                if not (1 <= vc_i <= bcap):
                    raise ValueError(f'Module {mid} byte_var_caps[{vn}]={vc_i} out of range 1..{bcap}')
                bvc[vn] = vc_i
        modules[mid] = {
            'id': mid,
            'model_rel': cfg['model'],
            'model_path': mpath,
            'sha256': actual_sha,
            'model': model,
            'prefix': prefix.lower(),
            'PREFIX': prefix.upper(),
            'capacity': cap,
            'byte_cap': bcap,
            'byte_var_caps': bvc,
            'arena_cap': acap,
            'free_state': free_state,
            'optional': bool(cfg.get('optional', False)),
            'states': states,
            'events': events,
            'messages': messages,
            'scalar_vars': scalar_vars,
            'byte_vars': byte_vars,
            'strings': codegen_lib.string_literals(model),
        }
        order.append(mid)
    return modules, order


def _ev_enum_sym(mod, ev_name: str) -> str:
    idx = mod['events'].index(ev_name)
    # Match codegen_lib unique_enum_names deterministically
    used = {}
    for i, name in enumerate(mod['events']):
        base = f"{mod['PREFIX']}_EV_{_sanitize_ident(name, upper=True)}"
        if base in used:
            base = f'{base}_{i}'
        used[base] = True
        if i == idx:
            return base
    raise AssertionError(ev_name)


def _state_enum_sym(mod, st_name: str) -> str:
    idx = mod['states'].index(st_name)
    used = {}
    for i, name in enumerate(mod['states']):
        base = f"{mod['PREFIX']}_STATE_{_sanitize_ident(name, upper=True)}"
        if base in used:
            base = f'{base}_{i}'
        used[base] = True
        if i == idx:
            return base
    raise AssertionError(st_name)


def _var_sym(mod, var_name: str):
    if var_name in mod['scalar_vars']:
        idx = mod['scalar_vars'].index(var_name)
        return ('scalar', idx, mod['model']['variables'][var_name]['type'])
    if var_name in mod['byte_vars']:
        idx = mod['byte_vars'].index(var_name)
        return ('bytes', idx, 'bytes')
    raise ValueError(f'Unknown var {var_name} in module {mod["id"]}')


def _field_idx(mod, msg_name: str, field_name: str):
    spec = mod['model']['messages'][msg_name]['fields']
    if field_name not in spec:
        raise ValueError(f'Unknown field {field_name} in {mod["id"]}.{msg_name}')
    return list(spec).index(field_name), spec[field_name]


def _render_arg_expr(arg_spec, src_mod, src_msg, src_slot_expr='it->src_slot',
                     item_expr='it->fields', mod_var_prefix='sys->m_'):
    if 'from_field' in arg_spec:
        fidx, _ = _field_idx(src_mod, src_msg, arg_spec['from_field'])
        return f'{item_expr}[{fidx}]'
    if arg_spec.get('from_source_slot'):
        return f'fsa_val_int((int64_t)({src_slot_expr}))'
    if 'from_source_var' in arg_spec:
        vname = arg_spec['from_source_var']
        kind, vidx, vtype = _var_sym(src_mod, vname)
        sm = f'(&{mod_var_prefix}{src_mod["id"]}[{src_slot_expr}])'
        if kind == 'bytes':
            return f'fsa_val_bytes({src_mod["prefix"]}_bvar_cptr({sm}, {vidx}), {sm}->blen[{vidx}])'
        if vtype == 'bool':
            return f'fsa_val_bool((int){sm}->v[{vidx}])'
        if vtype == 'seq32':
            return f'fsa_val_seq32((uint32_t){sm}->v[{vidx}])'
        return f'fsa_val_int({sm}->v[{vidx}])'
    if 'int' in arg_spec:
        return f'fsa_val_int({integer(int(arg_spec["int"]))})'
    if 'bool' in arg_spec:
        return f'fsa_val_bool({1 if arg_spec["bool"] else 0})'
    if 'seq32' in arg_spec:
        return f'fsa_val_seq32(UINT32_C({int(arg_spec["seq32"]) & 0xFFFFFFFF}))'
    if 'bytes' in arg_spec:
        vals = [int(x) & 0xFF for x in arg_spec['bytes']]
        if not vals:
            return 'fsa_val_bytes(NULL, 0U)'
        raw = ', '.join(str(x) for x in vals)
        return f'fsa_val_bytes((const uint8_t[]){{{raw}}}, {len(vals)}U)'
    if 'string_id' in arg_spec:
        return f'fsa_val_str_id({integer(int(arg_spec["string_id"]))})'
    raise ValueError(f'Unsupported arg_spec: {arg_spec!r}')


def render_system(recipe: dict, recipe_dir: Path, *, prefix: str = None, fast_dispatch: bool = True,
                  debug_names: bool = False):
    if recipe.get('schema') != SCHEMA:
        raise ValueError(f'Expected schema {SCHEMA}, got {recipe.get("schema")!r}')
    sys_name = prefix or recipe.get('system_name', 'fsa_system')
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', sys_name):
        raise ValueError(f'Invalid system_name: {sys_name}')
    pfx = sys_name.lower()
    PFX = sys_name.upper()

    bus_q_cap = int(recipe.get('bus_queue_cap', 32))
    bus_b_cap = int(recipe.get('bus_byte_cap', 8192))
    byte_cap_default = int(recipe.get('byte_cap_default', 2048))
    config_header = recipe.get('config_header')
    if config_header is not None:
        if not isinstance(config_header, str) or not re.fullmatch(r'[A-Za-z0-9_./-]+', config_header):
            raise ValueError(f'Invalid config_header: {config_header!r}')
    modules, mod_order = _load_modules(recipe, recipe_dir, byte_cap_default)
    recipe = check_interfaces(recipe, {mid: m["model"] for mid, m in modules.items()})
    hooks = recipe.get('architecture_hooks') or {}
    host_outputs = list(recipe.get('host_outputs', []))
    routes = recipe.get('routes', {})
    entrypoints = list(recipe.get('entrypoints', []))

    def _cap_mac(mid):
        return f'{PFX}_CAP_{_sanitize_ident(mid, upper=True)}'

    def _en_mac(mid):
        return f'{PFX}_ENABLE_{_sanitize_ident(mid, upper=True)}'

    # Compute max message fields across all modules for static bus storage
    max_msg_fields = 1
    max_arena = 1024
    max_bus_bytes_per_item = 1
    for m in modules.values():
        max_arena = max(max_arena, m['arena_cap'])
        for mspec in m['model']['messages'].values():
            fdict = mspec['fields']
            max_msg_fields = max(max_msg_fields, len(fdict))
            bcount = sum(1 for k in fdict.values() if k == 'bytes')
            if bcount > 0:
                max_bus_bytes_per_item = max(max_bus_bytes_per_item, bcount * min(m['byte_cap'], bus_b_cap))

    bus_pool_bytes = int(recipe.get('bus_pool_bytes', max(32768, 2 * max_bus_bytes_per_item)))
    if bus_pool_bytes < max_bus_bytes_per_item:
        raise ValueError(f'bus_pool_bytes ({bus_pool_bytes}) must be >= max_bus_bytes_per_item ({max_bus_bytes_per_item})')

    h = [
        f'/* Generated by Formal-Spec-Agent (system-codegen / {SCHEMA}) — do not edit manually. */',
        f'#ifndef {PFX}_SYSTEM_H',
        f'#define {PFX}_SYSTEM_H',
        '',
    ]
    if config_header:
        h.append(f'#include "{config_header}"')
        h.append('')
    h.extend([
        '#ifndef FSA_RUNTIME_SHARED',
        '#define FSA_RUNTIME_SHARED 1',
        '#endif',
        '#include "fsa_lib_runtime.h"',
        '',
        f'#ifndef {PFX}_BUS_QUEUE_CAP',
        f'#define {PFX}_BUS_QUEUE_CAP {bus_q_cap}',
        '#endif',
        f'#define {PFX}_BUS_MAX_FIELDS {max_msg_fields}',
        f'#ifndef {PFX}_SHARED_ARENA_CAP',
        f'#define {PFX}_SHARED_ARENA_CAP {max_arena}U',
        '#endif',
        f'#define {PFX}_BUS_ITEM_BYTES {max_bus_bytes_per_item}U',
        f'#ifndef {PFX}_BUS_POOL_BYTES',
        f'#define {PFX}_BUS_POOL_BYTES {bus_pool_bytes}U',
        '#endif',
        f'#ifndef {PFX}_ENABLE_ACTOR_HOOKS',
        f'#define {PFX}_ENABLE_ACTOR_HOOKS 1',
        '#endif',
        '',
    ])
    for mid in mod_order:
        mp = modules[mid]
        cmac = _cap_mac(mid)
        emac = _en_mac(mid)
        h.append(f'#ifndef {cmac}')
        h.append(f'#define {cmac} {mp["capacity"]}')
        h.append('#endif')
        if mp['optional']:
            h.append(f'#ifndef {emac}')
            h.append(f'#define {emac} 1')
            h.append('#endif')
        else:
            h.append(f'#define {emac} 1')
    h.append('')
    for mid in mod_order:
        mp = modules[mid]
        if mp['optional']:
            h.append(f'#if {_en_mac(mid)}')
            h.append(f'#include "{mp["prefix"]}.h"')
            h.append('#endif')
        else:
            h.append(f'#include "{mp["prefix"]}.h"')
    h.extend([
        '',
        'enum {',
    ])
    for i, mid in enumerate(mod_order):
        h.append(f'    {PFX}_MOD_{_sanitize_ident(mid, upper=True)} = {i},')
    h.append(f'    {PFX}_NUM_MODULES = {len(mod_order)}')
    h.append('};')
    h.append('')

    if host_outputs:
        h.append('enum {')
        for i, oid in enumerate(host_outputs):
            h.append(f'    {PFX}_OUT_{_sanitize_ident(oid, upper=True)} = {i},')
        h.append(f'    {PFX}_NUM_HOST_OUTPUTS = {len(host_outputs)}')
        h.append('};')
        h.append('')

    h.extend([
        f'typedef void (*{pfx}_host_output_fn)(void *ctx, int out_id, uint16_t src_slot, '
        f'const fsa_val_t *fields, int nfields);',
        '',
        'typedef struct {',
        '    uint8_t src_mod;',
        '    uint8_t in_arena;',
        '    uint16_t src_slot;',
        '    int msg_id;',
        '    int nfields;',
        f'    fsa_val_t fields[{PFX}_BUS_MAX_FIELDS];',
        '    uint32_t pool_off;',
        '    uint32_t pool_len;',
        f'}} {pfx}_bus_item_t;',
        '',
        'typedef union {',
    ])
    for mid in mod_order:
        mp = modules[mid]
        if mp['optional']:
            h.append(f'#if {_en_mac(mid)}')
            h.append(f'    {mp["prefix"]}_machine_t {mid};')
            h.append('#endif')
        else:
            h.append(f'    {mp["prefix"]}_machine_t {mid};')
    h.extend([
        f'}} {pfx}_saved_union_t;',
        '',
        f'typedef struct {pfx}_system {{',
    ])
    for mid in mod_order:
        mp = modules[mid]
        if mp['optional']:
            h.append(f'#if {_en_mac(mid)}')
            h.append(f'    {mp["prefix"]}_machine_t m_{mid}[{_cap_mac(mid)}];')
            h.append(f'    uint16_t evict_{mid};')
            h.append('#endif')
        else:
            h.append(f'    {mp["prefix"]}_machine_t m_{mid}[{_cap_mac(mid)}];')
            h.append(f'    uint16_t evict_{mid};')
    h.extend([
        f'    {pfx}_bus_item_t bus[{PFX}_BUS_QUEUE_CAP];',
        f'    uint8_t bus_pool[{PFX}_BUS_POOL_BYTES];',
        '    uint32_t bus_pool_head;',
        '    uint32_t bus_pool_tail;',
        '    uint32_t bus_pool_used;',
        '    uint16_t bus_head;',
        '    uint16_t bus_tail;',
        '    uint16_t bus_count;',
        '    uint8_t shared_arena_buf[' + f'{PFX}_SHARED_ARENA_CAP];',
        f'    {pfx}_saved_union_t shared_saved;',
        f'    {pfx}_host_output_fn on_output;',
        '    void *output_ctx;',
        '    uint32_t arena_used;',
        '    uint8_t *arena_hr_ptr;',
        '    uint16_t arena_hr_len;',
        '    uint16_t arena_hr_avail;',
        '    uint8_t arena_queued;',
        '    int bus_overflow;',
        '    int initialized;',
        f'}} {pfx}_system_t;',
        '',
        f'int {pfx}_init({pfx}_system_t *sys, {pfx}_host_output_fn on_output, void *output_ctx);',
        f'int {pfx}_shutdown({pfx}_system_t *sys, int64_t now_ms);',
        f'int {pfx}_tick({pfx}_system_t *sys, int64_t now_ms);',
        f'int64_t {pfx}_next_due_ms(const {pfx}_system_t *sys);',
        f'int {pfx}_run_ep({pfx}_system_t *sys, int64_t now_ms, int hook_kind, int mod_id, int slot, int event, const fsa_val_t *args, int nargs);',
        '',
        f'static inline uint16_t {pfx}_copy_bytes(const uint8_t *src, uint16_t len, uint8_t *dst, uint16_t cap) {{',
        '    uint16_t n = len < cap ? len : cap;',
        '    if (dst && n > 0U) memcpy(dst, src, n);',
        '    return n;',
        '}',
        '',
    ])

    def _mod_enum_h(mid):
        return f'{PFX}_MOD_{_sanitize_ident(mid, upper=True)}'

    for mid in mod_order:
        mp = modules[mid]
        cmac = _cap_mac(mid)
        emac = _en_mac(mid)
        if mp['optional']:
            h.append(f'static inline int {pfx}_alloc_{mid}({pfx}_system_t *sys) {{')
            h.append(f'#if {emac}')
            if mp['free_state'] is not None:
                fst = _state_enum_sym(mp, mp['free_state'])
                h.append('    if (!sys) return -1;')
                h.append(f'    for (int i = 0; i < {cmac}; i++) {{')
                h.append(f'        if (sys->m_{mid}[i].state == {fst}) return i;')
                h.append('    }')
                h.append('    return -1;')
            else:
                h.append('    (void)sys; return 0;')
            h.append('#else')
            h.append('    (void)sys; return -1;')
            h.append('#endif')
            h.append('}')
            h.append(f'static inline int {pfx}_get_{mid}_state(const {pfx}_system_t *sys, int slot) {{')
            h.append(f'#if {emac}')
            h.append(f'    if (!sys || slot < 0 || slot >= {cmac}) return -1;')
            h.append(f'    return sys->m_{mid}[slot].state;')
            h.append('#else')
            h.append('    (void)sys; (void)slot; return -1;')
            h.append('#endif')
            h.append('}')
            h.append(f'static inline int64_t {pfx}_get_{mid}_var_int(const {pfx}_system_t *sys, int slot, int var_idx) {{')
            h.append(f'#if {emac}')
            h.append(f'    if (!sys || slot < 0 || slot >= {cmac} || var_idx < 0 || var_idx >= {mp["prefix"].upper()}_NUM_SCALAR_VARS) return 0;')
            h.append(f'    return sys->m_{mid}[slot].v[var_idx];')
            h.append('#else')
            h.append('    (void)sys; (void)slot; (void)var_idx; return 0;')
            h.append('#endif')
            h.append('}')
            if mp['byte_vars']:
                h.append(f'static inline uint16_t {pfx}_get_{mid}_var_bytes(const {pfx}_system_t *sys, int slot, int bvar_idx, uint8_t *dst, uint16_t cap) {{')
                h.append(f'#if {emac}')
                h.append(f'    if (!sys || slot < 0 || slot >= {cmac} || bvar_idx < 0 || bvar_idx >= {mp["prefix"].upper()}_NUM_BYTE_VARS) return 0U;')
                h.append(f'    return {pfx}_copy_bytes({mp["prefix"]}_bvar_cptr(&sys->m_{mid}[slot], bvar_idx), sys->m_{mid}[slot].blen[bvar_idx], dst, cap);')
                h.append('#else')
                h.append('    (void)sys; (void)slot; (void)bvar_idx; (void)dst; (void)cap; return 0U;')
                h.append('#endif')
                h.append('}')
        else:
            h.append(f'static inline int {pfx}_alloc_{mid}({pfx}_system_t *sys) {{')
            if mp['free_state'] is not None:
                fst = _state_enum_sym(mp, mp['free_state'])
                h.append('    if (!sys) return -1;')
                h.append(f'    for (int i = 0; i < {cmac}; i++) {{')
                h.append(f'        if (sys->m_{mid}[i].state == {fst}) return i;')
                h.append('    }')
                h.append('    return -1;')
            else:
                h.append('    (void)sys; return 0;')
            h.append('}')
            h.append(f'static inline int {pfx}_get_{mid}_state(const {pfx}_system_t *sys, int slot) {{')
            h.append(f'    if (!sys || slot < 0 || slot >= {cmac}) return -1;')
            h.append(f'    return sys->m_{mid}[slot].state;')
            h.append('}')
            h.append(f'static inline int64_t {pfx}_get_{mid}_var_int(const {pfx}_system_t *sys, int slot, int var_idx) {{')
            h.append(f'    if (!sys || slot < 0 || slot >= {cmac} || var_idx < 0 || var_idx >= {mp["prefix"].upper()}_NUM_SCALAR_VARS) return 0;')
            h.append(f'    return sys->m_{mid}[slot].v[var_idx];')
            h.append('}')
            if mp['byte_vars']:
                h.append(f'static inline uint16_t {pfx}_get_{mid}_var_bytes(const {pfx}_system_t *sys, int slot, int bvar_idx, uint8_t *dst, uint16_t cap) {{')
                h.append(f'    if (!sys || slot < 0 || slot >= {cmac} || bvar_idx < 0 || bvar_idx >= {mp["prefix"].upper()}_NUM_BYTE_VARS) return 0U;')
                h.append(f'    return {pfx}_copy_bytes({mp["prefix"]}_bvar_cptr(&sys->m_{mid}[slot], bvar_idx), sys->m_{mid}[slot].blen[bvar_idx], dst, cap);')
                h.append('}')

    h.append('')
    for ep in entrypoints:
        ep_name = ep['name']
        tmid = ep['target']
        tmod = modules[tmid]
        tmod_enum = _mod_enum_h(tmid)
        ev_sym = _ev_enum_sym(tmod, ep['event'])
        slot_mode = ep.get('slot_mode', 'singleton')
        params = [f'{pfx}_system_t *sys', 'int64_t now_ms']
        param_names = ['sys', 'now_ms']
        if slot_mode == 'slot_arg':
            params.append('int slot')
            param_names.append('slot')
        arg_vals = []
        for prm in ep.get('params', []):
            pt = prm['type']
            pn = prm['name']
            if pt == 'bytes':
                params.extend([f'const uint8_t *{pn}_ptr', f'uint16_t {pn}_len'])
                param_names.extend([f'{pn}_ptr', f'{pn}_len'])
                arg_vals.append(f'fsa_val_bytes({pn}_ptr, {pn}_len)')
            elif pt == 'bool':
                params.append(f'int {pn}')
                param_names.append(pn)
                arg_vals.append(f'fsa_val_bool({pn})')
            elif pt == 'seq32':
                params.append(f'uint32_t {pn}')
                param_names.append(pn)
                arg_vals.append(f'fsa_val_seq32({pn})')
            elif pt == 'string':
                params.append(f'int64_t {pn}')
                param_names.append(pn)
                arg_vals.append(f'fsa_val_str_id({pn})')
            else:
                params.append(f'int64_t {pn}')
                param_names.append(pn)
                arg_vals.append(f'fsa_val_int({pn})')
        slot_expr = 'slot' if slot_mode == 'slot_arg' else '0'
        hkind = 1 if ep.get('is_rx') else (2 if ep.get('is_api') else 0)
        h.append(f'static inline int {pfx}_{ep_name}({", ".join(params)}) {{')
        if tmod['optional']:
            h.append(f'#if {_en_mac(tmid)}')
        if arg_vals:
            h.append(f'    fsa_val_t args[{len(arg_vals)}] = {{ {", ".join(arg_vals)} }};')
            h.append(f'    return {pfx}_run_ep(sys, now_ms, {hkind}, {tmod_enum}, {slot_expr}, {ev_sym}, args, {len(arg_vals)});')
        else:
            h.append(f'    return {pfx}_run_ep(sys, now_ms, {hkind}, {tmod_enum}, {slot_expr}, {ev_sym}, NULL, 0);')
        if tmod['optional']:
            h.append('#else')
            h.append('    ' + ' '.join(f'(void){pn};' for pn in param_names))
            h.append('    return -FSA_ERR_UNCOVERED;')
            h.append('#endif')
        h.append('}')
    h.extend(['', f'#endif /* {PFX}_SYSTEM_H */', ''])

    # Build C source
    c = [
        f'/* Generated by Formal-Spec-Agent (system-codegen / {SCHEMA}) — do not edit manually. */',
        '#define FSA_RUNTIME_IMPLEMENTATION 1',
        f'#include "{pfx}.h"',
        '',
        f'typedef struct {{',
        f'    {pfx}_system_t *sys;',
        '    uint8_t src_mod;',
        '    uint16_t src_slot;',
        '    fsa_arena_t *arena;',
        f'}} {pfx}_emit_ctx_t;',
        '',
        f'static int {pfx}_try_direct_output({pfx}_system_t *sys, uint8_t src_mod, uint16_t src_slot, int msg_id, const fsa_val_t *fields, int nfields);',
        '',
        f'static void {pfx}_on_mod_emit(void *raw_ctx, int msg_id, const fsa_val_t *fields, int nfields) {{',
        f'    {pfx}_emit_ctx_t *ec = ({pfx}_emit_ctx_t *)raw_ctx;',
        f'    {pfx}_system_t *sys = ec->sys;',
        f'    if (!sys || nfields < 0 || nfields > {PFX}_BUS_MAX_FIELDS) {{',
        '        if (sys) sys->bus_overflow = 1;',
        '        return;',
        '    }',
        f'    if (sys->bus_count == 0U && {pfx}_try_direct_output(sys, ec->src_mod, ec->src_slot, msg_id, fields, nfields)) {{',
        '        return;',
        '    }',
        f'    if (sys->bus_count >= {PFX}_BUS_QUEUE_CAP) {{',
        '        sys->bus_overflow = 1;',
        '        return;',
        '    }',
        f'    if (ec->arena != NULL && !ec->arena->no_retain && sys->bus_count == 0U && !sys->arena_queued &&',
        f'        ec->arena->used <= (uint32_t)({PFX}_SHARED_ARENA_CAP / 2U)) {{',
        '        uintptr_t base = (uintptr_t)sys->shared_arena_buf;',
        '        uint32_t aused = ec->arena->used;',
        '        int all_in = 1;',
        '        for (int i = 0; i < nfields; i++) {',
        '            if (fields[i].kind == FSA_KIND_BYTES && fields[i].bytes.len > 0U) {',
        '                const uint8_t *fp = fields[i].bytes.ptr;',
        '                uintptr_t faddr = (uintptr_t)fp;',
        '                if (!fp || faddr < base) { all_in = 0; break; }',
        '                size_t off_a = (size_t)(faddr - base);',
        '                if (off_a > (size_t)aused || (size_t)aused - off_a < (size_t)fields[i].bytes.len) {',
        '                    all_in = 0;',
        '                    break;',
        '                }',
        '            }',
        '        }',
        '        if (all_in) {',
        f'            {pfx}_bus_item_t *it = &sys->bus[sys->bus_tail];',
        '            it->src_mod = ec->src_mod;',
        '            it->in_arena = 1U;',
        '            it->src_slot = ec->src_slot;',
        '            it->msg_id = msg_id;',
        '            it->nfields = nfields;',
        '            it->pool_off = 0U;',
        '            it->pool_len = 0U;',
        '            for (int i = 0; i < nfields; i++) {',
        '                it->fields[i] = fields[i];',
        '            }',
        f'            sys->bus_tail = (uint16_t)((sys->bus_tail + 1U) % (uint16_t){PFX}_BUS_QUEUE_CAP);',
        '            sys->bus_count++;',
        '            sys->arena_used = aused;',
        '            sys->arena_hr_ptr = ec->arena->hr_ptr;',
        '            sys->arena_hr_len = ec->arena->hr_len;',
        '            sys->arena_hr_avail = ec->arena->hr_avail;',
        '            sys->arena_queued = 1U;',
        '            return;',
        '        }',
        '    }',
        '    uint32_t need = 0U;',
        '    for (int i = 0; i < nfields; i++) {',
        '        if (fields[i].kind == FSA_KIND_BYTES && fields[i].bytes.len > 0U && fields[i].bytes.ptr) {',
        '            need += (uint32_t)fields[i].bytes.len;',
        '        }',
        '    }',
        '    uint32_t off = 0U;',
        '    if (need > 0U) {',
        f'        if (need > (uint32_t){PFX}_BUS_POOL_BYTES) {{',
        '            sys->bus_overflow = 1;',
        '            return;',
        '        }',
        '        if (sys->bus_pool_used == 0U) {',
        '            sys->bus_pool_head = 0U;',
        '            sys->bus_pool_tail = need;',
        '            off = 0U;',
        '        } else if (sys->bus_pool_tail > sys->bus_pool_head) {',
        f'            if ((uint32_t){PFX}_BUS_POOL_BYTES - sys->bus_pool_tail >= need) {{',
        '                off = sys->bus_pool_tail;',
        '                sys->bus_pool_tail += need;',
        '            } else if (sys->bus_pool_head >= need) {',
        '                off = 0U;',
        '                sys->bus_pool_tail = need;',
        '            } else {',
        '                sys->bus_overflow = 1;',
        '                return;',
        '            }',
        '        } else {',
        '            if (sys->bus_pool_head - sys->bus_pool_tail >= need) {',
        '                off = sys->bus_pool_tail;',
        '                sys->bus_pool_tail += need;',
        '            } else {',
        '                sys->bus_overflow = 1;',
        '                return;',
        '            }',
        '        }',
        '        sys->bus_pool_used += need;',
        '    }',
        f'    {pfx}_bus_item_t *it = &sys->bus[sys->bus_tail];',
        '    it->src_mod = ec->src_mod;',
        '    it->in_arena = 0U;',
        '    it->src_slot = ec->src_slot;',
        '    it->msg_id = msg_id;',
        '    it->nfields = nfields;',
        '    it->pool_off = off;',
        '    it->pool_len = need;',
        '    uint32_t pos = 0U;',
        '    for (int i = 0; i < nfields; i++) {',
        '        it->fields[i] = fields[i];',
        '        if (fields[i].kind == FSA_KIND_BYTES && fields[i].bytes.len > 0U && fields[i].bytes.ptr) {',
        '            uint8_t *dst = sys->bus_pool + off + pos;',
        '            memcpy(dst, fields[i].bytes.ptr, fields[i].bytes.len);',
        '            it->fields[i].bytes.ptr = dst;',
        '            pos += (uint32_t)fields[i].bytes.len;',
        '        }',
        '    }',
        f'    sys->bus_tail = (uint16_t)((sys->bus_tail + 1U) % (uint16_t){PFX}_BUS_QUEUE_CAP);',
        '    sys->bus_count++;',
        '}',
        '',
    ]

    # Determine which modules have direct callers of `{pfx}_step_{mid}`
    referenced_mids = set()
    for ep in entrypoints:
        referenced_mids.add(ep['target'])
    for hk in ('port', 'actor'):
        if hooks.get(hk):
            referenced_mids.add(hooks[hk])

    def _collect_route_targets(rt):
        if isinstance(rt, list):
            for x in rt:
                _collect_route_targets(x)
            return
        if not isinstance(rt, dict):
            return
        if rt.get('kind') in ('singleton', 'slot_index', 'broadcast', 'upsert', 'match', 'fork_from_match'):
            referenced_mids.add(rt['target'])
        elif rt.get('kind') in ('lookup', 'lookup_chain'):
            for a in rt.get('attempts', []):
                referenced_mids.add(a['target'])
            if rt.get('target'):
                referenced_mids.add(rt['target'])
            _collect_route_targets(rt.get('on_miss'))

    for rv in routes.values():
        _collect_route_targets(rv)

    # Unified step dispatcher over referenced modules using shared arena + shared saved union
    c.extend([
        f'static int {pfx}_bytes_match(const uint8_t *a, uint16_t alen, fsa_slice_t b, int wild) {{',
        '    if (wild && alen == 0U) return 1;',
        '    if (wild) {',
        '        int all_zero = 1;',
        '        for (uint16_t k = 0U; k < alen; k++) {',
        '            if (a[k] != 0U) { all_zero = 0; break; }',
        '        }',
        '        if (all_zero && (wild == 2 || alen == b.len)) return 1;',
        '    }',
        '    return alen == b.len && (alen == 0U || memcmp(a, b.ptr, alen) == 0);',
        '}',
        '',
        f'static int {pfx}_step_mod({pfx}_system_t *sys, int mod_id, int slot, int64_t now_ms, int event, '
        f'const fsa_val_t *args, int nargs) {{',
        '    if (!sys || slot < 0) return -FSA_ERR_INVALID_ARG;',
        f'    fsa_arena_t arena = fsa_arena_make(sys->shared_arena_buf, (uint32_t){PFX}_SHARED_ARENA_CAP);',
        '    arena.used = sys->arena_used;',
        '    arena.hr_ptr = sys->arena_hr_ptr;',
        '    arena.hr_len = sys->arena_hr_len;',
        '    arena.hr_avail = sys->arena_hr_avail;',
        f'    {pfx}_emit_ctx_t ec = {{ sys, (uint8_t)mod_id, (uint16_t)slot, &arena }};',
        '    (void)now_ms; (void)event; (void)args; (void)nargs; (void)arena; (void)ec;',
        '    int rc = -FSA_ERR_INVALID_ARG;',
        '    switch (mod_id) {',
    ])
    for mid in mod_order:
        if mid not in referenced_mids:
            continue
        mp = modules[mid]
        mod_enum = f'{PFX}_MOD_{_sanitize_ident(mid, upper=True)}'
        if mp['optional']:
            c.append(f'#if {_en_mac(mid)}')
        c.extend([
            f'        case {mod_enum}:',
            f'            if (slot >= {_cap_mac(mid)}) return -FSA_ERR_INVALID_ARG;',
            f'            rc = {mp["prefix"]}_step_ws(&sys->m_{mid}[slot], now_ms, event, args, nargs, '
            f'{pfx}_on_mod_emit, &ec, &arena, &sys->shared_saved.{mid}, NULL);',
            '            break;',
        ])
        if mp['optional']:
            c.append('#endif')
    c.extend([
        '        default: return -FSA_ERR_INVALID_ARG;',
        '    }',
        '    if (rc == FSA_OK) {',
        '        sys->arena_hr_ptr = arena.hr_ptr;',
        '        sys->arena_hr_len = arena.hr_len;',
        '        sys->arena_hr_avail = arena.hr_avail;',
        '    } else if (!sys->arena_queued) {',
        '        sys->arena_hr_ptr = NULL;',
        '        sys->arena_hr_len = 0U;',
        '        sys->arena_hr_avail = 0U;',
        '    }',
        '    return rc;',
        '}',
        '',
    ])

    # Helper emitters for single route / lookup attempt
    def emit_when_check(when_list, src_mod, src_msg, fail_stmt, indent='        '):
        if not when_list:
            return
        conds = []
        for w in when_list:
            fidx, _ = _field_idx(src_mod, src_msg, w['field'])
            if 'int' in w:
                conds.append(f'(it->fields[{fidx}].i64 == {integer(int(w["int"]))})')
            elif 'bool' in w:
                conds.append(f'(it->fields[{fidx}].i64 == {1 if w["bool"] else 0})')
            elif 'bytes_len' in w:
                conds.append(f'(it->fields[{fidx}].bytes.len == {int(w["bytes_len"])}U)')
            else:
                raise ValueError(f'Unsupported when_field_eq: {w}')
        c.append(f'{indent}if (!({" && ".join(conds)})) {fail_stmt}')

    def _is_fields_prefix(args_spec, src_mod, src_msg):
        if not args_spec:
            return False
        for idx, a in enumerate(args_spec):
            if not isinstance(a, dict):
                return False
            if 'field' in a:
                fname = a['field']
            elif 'from_field' in a and len(a) == 1:
                fname = a['from_field']
            else:
                return False
            fidx, _ = _field_idx(src_mod, src_msg, fname)
            if fidx != idx:
                return False
        return True

    attempt_counter = [0]

    def emit_match_loop(step_cfg, src_mod, src_msg, mode, matched_flag_var, indent='            '):
        tmid = step_cfg['target']
        tmod = modules[tmid]
        tcap = _cap_mac(tmid)
        ev_sym = _ev_enum_sym(tmod, step_cfg['event'])
        args_spec = step_cfg.get('args', [])
        aid = attempt_counter[0]
        attempt_counter[0] += 1
        c.append(f'{indent}{{')
        emit_when_check(step_cfg.get('when_field_eq'), src_mod, src_msg, f'goto skip_attempt_{aid};', indent + '    ')
        c.append(f'{indent}    int target_slot = -1;')
        c.append(f'{indent}    for (int i = 0; i < {tcap}; i++) {{')
        c.append(f'{indent}        const {tmod["prefix"]}_machine_t *cand = &sys->m_{tmid}[i];')
        if step_cfg.get('in_states'):
            st_cond = ' || '.join(f'cand->state == {_state_enum_sym(tmod, s)}' for s in step_cfg['in_states'])
            c.append(f'{indent}        if (!({st_cond})) continue;')
        if step_cfg.get('not_in_states'):
            st_cond = ' || '.join(f'cand->state == {_state_enum_sym(tmod, s)}' for s in step_cfg['not_in_states'])
            c.append(f'{indent}        if ({st_cond}) continue;')
        if mode == 'upsert' and tmod['free_state'] is not None and not step_cfg.get('not_in_states'):
            c.append(f'{indent}        if (cand->state == {_state_enum_sym(tmod, tmod["free_state"])}) continue;')
        for mv in step_cfg.get('match_vars', []):
            vkind, vidx, _ = _var_sym(tmod, mv['var'])
            if 'from_field' not in mv:
                if vkind == 'bytes':
                    raise ValueError(f'Constant match_vars on bytes var {mv["var"]} not supported')
                if 'int' in mv:
                    c.append(f'{indent}        if (cand->v[{vidx}] != {integer(int(mv["int"]))}) continue;')
                elif 'bool' in mv:
                    c.append(f'{indent}        if (cand->v[{vidx}] != {1 if mv["bool"] else 0}) continue;')
                else:
                    raise ValueError(f'Unsupported match_vars entry: {mv}')
                continue
            fidx, _ = _field_idx(src_mod, src_msg, mv['from_field'])
            wild_any = bool(mv.get('wildcard_zero_any_len', False))
            wild = bool(mv.get('wildcard_empty_or_zero', False))
            if vkind == 'bytes':
                wmode = 2 if wild_any else (1 if wild else 0)
                c.append(f'{indent}        if (!{pfx}_bytes_match({tmod["prefix"]}_bvar_cptr(cand, {vidx}), cand->blen[{vidx}], it->fields[{fidx}].bytes, {wmode})) continue;')
            else:
                if wild:
                    c.append(f'{indent}        if (!(cand->v[{vidx}] == 0 || cand->v[{vidx}] == it->fields[{fidx}].i64)) continue;')
                else:
                    c.append(f'{indent}        if (cand->v[{vidx}] != it->fields[{fidx}].i64) continue;')
        c.append(f'{indent}        target_slot = i; break;')
        c.append(f'{indent}    }}')

        if mode == 'upsert':
            if tmod['free_state'] is None:
                raise ValueError(f'upsert requires free_state on {tmid}')
            c.append(f'{indent}    if (target_slot < 0) target_slot = {pfx}_upsert_slot_{tmid}(sys);')

        if mode == 'fork_from_match':
            if tmod['free_state'] is None:
                raise ValueError(f'fork_from_match requires free_state on {tmid}')
            fkey = _fork_sig(tmid, step_cfg)
            fidx = fork_idx_map[fkey]
            c.append(f'{indent}    if (target_slot >= 0) {{')
            c.append(f'{indent}        target_slot = {pfx}_fork_{fidx}(sys, target_slot);')
            c.append(f'{indent}        if (target_slot < 0) {matched_flag_var} = 1;')
            c.append(f'{indent}    }}')

        c.append(f'{indent}    if (target_slot >= 0) {{')
        tmod_enum = f'{PFX}_MOD_{_sanitize_ident(tmid, upper=True)}'
        if args_spec:
            if _is_fields_prefix(args_spec, src_mod, src_msg):
                c.append(f'{indent}        (void){pfx}_step_mod(sys, {tmod_enum}, target_slot, now_ms, {ev_sym}, it->fields, {len(args_spec)});')
            else:
                rendered = [_render_arg_expr(a, src_mod, src_msg) for a in args_spec]
                c.append(f'{indent}        fsa_val_t rargs[{len(args_spec)}] = {{ {", ".join(rendered)} }};')
                c.append(f'{indent}        (void){pfx}_step_mod(sys, {tmod_enum}, target_slot, now_ms, {ev_sym}, rargs, {len(args_spec)});')
        else:
            c.append(f'{indent}        (void){pfx}_step_mod(sys, {tmod_enum}, target_slot, now_ms, {ev_sym}, NULL, 0);')
        c.append(f'{indent}        {matched_flag_var} = 1;')
        c.append(f'{indent}    }}')
        if step_cfg.get('when_field_eq'):
            c.append(f'{indent}skip_attempt_{aid}: (void)0;')
        c.append(f'{indent}}}')

    def emit_single_route(route, src_mod, src_msg, indent='        '):
        rk = route['kind']
        if rk == 'host_out':
            oid = f'{PFX}_OUT_{_sanitize_ident(route["out_id"], upper=True)}'
            lid = attempt_counter[0]
            attempt_counter[0] += 1
            c.append(f'{indent}{{')
            if route.get('when_field_eq'):
                emit_when_check(route['when_field_eq'], src_mod, src_msg, f'goto skip_host_out_{lid};', indent + '    ')
            if route.get('fields'):
                if _is_fields_prefix(route['fields'], src_mod, src_msg):
                    c.append(f'{indent}    if (sys->on_output) sys->on_output(sys->output_ctx, {oid}, it->src_slot, it->fields, {len(route["fields"])});')
                else:
                    rendered = [_render_arg_expr(a, src_mod, src_msg) for a in route['fields']]
                    c.append(f'{indent}    fsa_val_t hargs[{len(rendered)}] = {{ {", ".join(rendered)} }};')
                    c.append(f'{indent}    if (sys->on_output) sys->on_output(sys->output_ctx, {oid}, it->src_slot, hargs, {len(rendered)});')
            else:
                c.append(f'{indent}    if (sys->on_output) sys->on_output(sys->output_ctx, {oid}, it->src_slot, it->fields, it->nfields);')
            if route.get('when_field_eq'):
                c.append(f'{indent}skip_host_out_{lid}: (void)0;')
            c.append(f'{indent}}}')
        elif rk in ('singleton', 'slot_index'):
            tmid = route['target']
            tmod = modules[tmid]
            tmod_enum = f'{PFX}_MOD_{_sanitize_ident(tmid, upper=True)}'
            ev_sym = _ev_enum_sym(tmod, route['event'])
            args_spec = route.get('args', [])
            slot_expr = '0' if rk == 'singleton' else _render_arg_expr(route['slot'], src_mod, src_msg) + '.i64'
            lid = attempt_counter[0]
            attempt_counter[0] += 1
            if tmod['optional']:
                c.append(f'#if {_en_mac(tmid)}')
            c.append(f'{indent}{{')
            if route.get('when_field_eq'):
                emit_when_check(route['when_field_eq'], src_mod, src_msg, f'goto skip_route_{lid};', indent + '    ')
            if args_spec:
                if _is_fields_prefix(args_spec, src_mod, src_msg):
                    c.append(f'{indent}    (void){pfx}_step_mod(sys, {tmod_enum}, (int)({slot_expr}), now_ms, {ev_sym}, it->fields, {len(args_spec)});')
                else:
                    rendered = [_render_arg_expr(a, src_mod, src_msg) for a in args_spec]
                    c.append(f'{indent}    fsa_val_t rargs[{len(args_spec)}] = {{ {", ".join(rendered)} }};')
                    c.append(f'{indent}    (void){pfx}_step_mod(sys, {tmod_enum}, (int)({slot_expr}), now_ms, {ev_sym}, rargs, {len(args_spec)});')
            else:
                c.append(f'{indent}    (void){pfx}_step_mod(sys, {tmod_enum}, (int)({slot_expr}), now_ms, {ev_sym}, NULL, 0);')
            if route.get('when_field_eq'):
                c.append(f'{indent}skip_route_{lid}: (void)0;')
            c.append(f'{indent}}}')
            if tmod['optional']:
                c.append('#endif')
        elif rk in ('match', 'upsert', 'fork_from_match'):
            tmid = route['target']
            tmod = modules[tmid]
            c.append(f'{indent}{{')
            c.append(f'{indent}    int matched = 0;')
            if tmod['optional']:
                c.append(f'#if {_en_mac(tmid)}')
            emit_match_loop(route, src_mod, src_msg, rk, 'matched', indent + '    ')
            if tmod['optional']:
                c.append('#endif')
            if route.get('on_miss'):
                c.append(f'{indent}    if (!matched) {{')
                emit_single_route(route['on_miss'], src_mod, src_msg, indent + '        ')
                c.append(f'{indent}    }}')
            else:
                c.append(f'{indent}    (void)matched;')
            c.append(f'{indent}}}')
        elif rk == 'lookup_chain':
            c.append(f'{indent}{{')
            c.append(f'{indent}    int matched = 0;')
            for att in route.get('attempts', []):
                ak = att['kind']
                if ak not in ('match', 'fork_from_match', 'upsert'):
                    raise ValueError(f'Unsupported lookup_chain attempt kind: {ak}')
                tmod = modules[att['target']]
                if tmod['optional']:
                    c.append(f'#if {_en_mac(att["target"])}')
                c.append(f'{indent}    if (!matched) {{')
                emit_match_loop(att, src_mod, src_msg, ak, 'matched', indent + '        ')
                c.append(f'{indent}    }}')
                if tmod['optional']:
                    c.append('#endif')
            if route.get('on_miss'):
                c.append(f'{indent}    if (!matched) {{')
                emit_single_route(route['on_miss'], src_mod, src_msg, indent + '        ')
                c.append(f'{indent}    }}')
            else:
                c.append(f'{indent}    (void)matched;')
            c.append(f'{indent}}}')
        else:
            raise ValueError(f'Unsupported route kind: {rk}')

    # Emit shared upsert slot allocator/evictor and fork_from_match helpers
    fork_idx_map = {}
    fork_specs = []

    def _fork_sig(tmid, step_cfg):
        return (
            tmid,
            tuple(step_cfg.get('copy_vars', [])),
            step_cfg.get('backlog_var') or '',
            step_cfg.get('parent_slot_var') or '',
            tuple(step_cfg.get('backlog_states') or []),
        )

    def _collect_fork_specs(rv):
        if not rv:
            return
        rlist = rv if isinstance(rv, list) else [rv]
        for item in rlist:
            if item.get('kind') == 'fork_from_match' and item.get('target'):
                sig = _fork_sig(item['target'], item)
                if sig not in fork_idx_map:
                    fork_idx_map[sig] = len(fork_specs)
                    fork_specs.append((item['target'], item))
            for att in item.get('attempts', []):
                if att.get('kind') == 'fork_from_match' and att.get('target'):
                    sig = _fork_sig(att['target'], att)
                    if sig not in fork_idx_map:
                        fork_idx_map[sig] = len(fork_specs)
                        fork_specs.append((att['target'], att))
            _collect_fork_specs(item.get('on_miss'))

    for rv in routes.values():
        _collect_fork_specs(rv)

    for fidx, (tmid, step_cfg) in enumerate(fork_specs):
        tmod = modules[tmid]
        tcap = _cap_mac(tmid)
        if tmod['free_state'] is None:
            raise ValueError(f'fork_from_match requires free_state on {tmid}')
        fst = _state_enum_sym(tmod, tmod['free_state'])
        if tmod['optional']:
            c.append(f'#if {_en_mac(tmid)}')
        c.append(f'static int {pfx}_fork_{fidx}({pfx}_system_t *sys, int target_slot) {{')
        c.append('    int child = -1;')
        bk_var = step_cfg.get('backlog_var')
        if bk_var:
            bk_kind, bvi, _ = _var_sym(tmod, bk_var)
            if bk_kind == 'bytes':
                raise ValueError(f'backlog_var {bk_var} must be scalar')
            p_var = step_cfg.get('parent_slot_var')
            if not p_var:
                raise ValueError('backlog_var requires parent_slot_var on fork_from_match')
            _, pvi, _ = _var_sym(tmod, p_var)
            bk_states = step_cfg.get('backlog_states') or []
            if not bk_states:
                raise ValueError('backlog_var requires non-empty backlog_states on fork_from_match')
            bk_cond = ' || '.join(f'bkc->state == {_state_enum_sym(tmod, s)}' for s in bk_states)
            c.extend([
                f'    int64_t bk_max = sys->m_{tmid}[target_slot].v[{bvi}];',
                '    int64_t bk_cur = 0;',
                f'    for (int i = 0; i < {tcap}; i++) {{',
                f'        const {tmod["prefix"]}_machine_t *bkc = &sys->m_{tmid}[i];',
                f'        if (({bk_cond}) && bkc->v[{pvi}] == (int64_t)target_slot) bk_cur++;',
                '    }',
                '    if (bk_cur < bk_max) {',
                f'        for (int i = 0; i < {tcap}; i++) {{',
                f'            if (sys->m_{tmid}[i].state == {fst}) {{ child = i; break; }}',
                '        }',
                '    }',
            ])
        else:
            c.extend([
                f'    for (int i = 0; i < {tcap}; i++) {{',
                f'        if (sys->m_{tmid}[i].state == {fst}) {{ child = i; break; }}',
                '    }',
            ])
        c.append('    if (child < 0) return -1;')
        c.append(f'    {tmod["prefix"]}_init(&sys->m_{tmid}[child]);')
        for cv in step_cfg.get('copy_vars', []):
            ckind, cidx, _ = _var_sym(tmod, cv)
            if ckind == 'bytes':
                c.extend([
                    f'    sys->m_{tmid}[child].blen[{cidx}] = sys->m_{tmid}[target_slot].blen[{cidx}];',
                    f'    if (sys->m_{tmid}[child].blen[{cidx}] > 0U) {{',
                    f'        memcpy({tmod["prefix"]}_bvar_ptr(&sys->m_{tmid}[child], {cidx}), '
                    f'{tmod["prefix"]}_bvar_cptr(&sys->m_{tmid}[target_slot], {cidx}), sys->m_{tmid}[child].blen[{cidx}]);',
                    '    }',
                ])
            else:
                c.append(f'    sys->m_{tmid}[child].v[{cidx}] = sys->m_{tmid}[target_slot].v[{cidx}];')
        if step_cfg.get('parent_slot_var'):
            _, pvi, _ = _var_sym(tmod, step_cfg['parent_slot_var'])
            c.append(f'    sys->m_{tmid}[child].v[{pvi}] = (int64_t)target_slot;')
        c.extend([
            '    return child;',
            '}',
            '',
        ])
        if tmod['optional']:
            c.append('#endif')
            c.append('')

    upsert_mids = []
    upsert_seen = set()

    def _collect_upsert_targets(rv):
        if not rv:
            return
        rlist = rv if isinstance(rv, list) else [rv]
        for item in rlist:
            if item.get('kind') == 'upsert' and item.get('target'):
                tid = item['target']
                if tid not in upsert_seen:
                    upsert_seen.add(tid)
                    upsert_mids.append(tid)
            for att in item.get('attempts', []):
                if att.get('kind') == 'upsert' and att.get('target'):
                    tid = att['target']
                    if tid not in upsert_seen:
                        upsert_seen.add(tid)
                        upsert_mids.append(tid)
            _collect_upsert_targets(item.get('on_miss'))

    for rv in routes.values():
        _collect_upsert_targets(rv)

    for tmid in upsert_mids:
        tmod = modules[tmid]
        tcap = _cap_mac(tmid)
        if tmod['free_state'] is None:
            raise ValueError(f'upsert requires free_state on {tmid}')
        fst = _state_enum_sym(tmod, tmod['free_state'])
        if tmod['optional']:
            c.append(f'#if {_en_mac(tmid)}')
        c.extend([
            f'static int {pfx}_upsert_slot_{tmid}({pfx}_system_t *sys) {{',
            f'    for (int i = 0; i < {tcap}; i++) {{',
            f'        if (sys->m_{tmid}[i].state == {fst}) return i;',
            '    }',
            f'    int slot = (int)(sys->evict_{tmid} % (uint16_t){tcap});',
            f'    sys->evict_{tmid}++;',
            f'    {tmod["prefix"]}_init(&sys->m_{tmid}[slot]);',
            '    return slot;',
            '}',
            '',
        ])
        if tmod['optional']:
            c.append('#endif')
            c.append('')

    # Emit drain_bus with O(1) flat route table and deduplicated complex route bodies
    lbl_re = re.compile(r'\bskip_(?:attempt|host_out|route)_\d+\b')
    rbody_map = {}
    rbody_list = []
    # route_entries: list of (kind, opt_mid_or_none, dst_expr, ev_expr, nargs)
    # kind: 255 = noop, 0 = direct host_out, 1 = direct singleton, 2 = complex rbody
    route_entries = [(255, None, '0U', '0U', 0)]
    route_entry_map = {route_entries[0]: 0}
    mod_msg_grid = {}
    for mid in mod_order:
        mp = modules[mid]
        grid_row = {}
        for rkey, rval in routes.items():
            rmod, rmsg = rkey.split('.', 1)
            if rmod != mid:
                continue
            rlist = rval if isinstance(rval, list) else [rval]
            mid_idx = mp['messages'].index(rmsg)
            r0 = rlist[0]
            rk0 = r0.get('kind')
            if (len(rlist) == 1 and rk0 == 'host_out'
                    and not r0.get('when_field_eq') and not r0.get('fields')):
                oid = f'{PFX}_OUT_{_sanitize_ident(r0["out_id"], upper=True)}'
                ent = (0, None, f'(uint16_t){oid}', '0U', 0)
            elif (len(rlist) == 1 and rk0 == 'singleton'
                    and not r0.get('when_field_eq')
                    and (not r0.get('args') or _is_fields_prefix(r0['args'], mp, rmsg))):
                tmid = r0['target']
                tmod = modules[tmid]
                tmod_enum = f'{PFX}_MOD_{_sanitize_ident(tmid, upper=True)}'
                ev_sym = _ev_enum_sym(tmod, r0['event'])
                nargs = len(r0.get('args') or [])
                opt_guard = tmid if tmod['optional'] else None
                ent = (1, opt_guard, f'(uint16_t){tmod_enum}', f'(uint16_t){ev_sym}', nargs)
            else:
                mark = len(c)
                for r in rlist:
                    emit_single_route(r, mp, rmsg, '            ')
                raw_body = c[mark:]
                del c[mark:]
                lbl_idx = {}

                def _norm_lbl(match):
                    sym = match.group(0)
                    if sym not in lbl_idx:
                        lbl_idx[sym] = f'__LBL_{len(lbl_idx)}__'
                    return lbl_idx[sym]

                norm_body = [lbl_re.sub(_norm_lbl, ln) for ln in raw_body]
                norm_key = '\n'.join(norm_body)
                if norm_key not in rbody_map:
                    rbody_map[norm_key] = len(rbody_list)
                    rbody_list.append(norm_body)
                ent = (2, None, f'{rbody_map[norm_key]}U', '0U', 0)
            if ent not in route_entry_map:
                route_entry_map[ent] = len(route_entries)
                route_entries.append(ent)
            grid_row[mid_idx] = route_entry_map[ent]
        mod_msg_grid[mid] = grid_row

    max_msgs = max((len(modules[m]['messages']) for m in mod_order), default=0)
    idx_type = 'uint8_t' if len(route_entries) <= 255 else 'uint16_t'
    if max_msgs > 0:
        c.extend([
            'typedef struct {',
            '    uint8_t kind;',
            '    uint16_t dst;',
            '    uint16_t ev;',
            '    uint8_t nargs;',
            f'}} {pfx}_route_entry_t;',
            '',
            f'static const {pfx}_route_entry_t {pfx}_route_tbl[{len(route_entries)}] = {{',
        ])
        for rk_e, opt_mid, dst_e, ev_e, na_e in route_entries:
            if opt_mid:
                c.append(f'#if {_en_mac(opt_mid)}')
            c.append(f'    {{ {rk_e}U, {dst_e}, {ev_e}, {na_e}U }},')
            if opt_mid:
                c.append('#else')
                c.append('    { 255U, 0U, 0U, 0U },')
                c.append('#endif')
        c.append('};')
        c.append('')
        c.append(f'static const {idx_type} {pfx}_mod_msg_route[{PFX}_NUM_MODULES][{max_msgs}] = {{')
        for mid in mod_order:
            grow = mod_msg_grid[mid]
            vals = [f'{grow.get(j, 0)}U' for j in range(max_msgs)]
            if modules[mid]['optional']:
                c.append(f'#if {_en_mac(mid)}')
                c.append('    { ' + ', '.join(vals) + ' },')
                c.append('#else')
                c.append('    { 0U },')
                c.append('#endif')
            else:
                c.append('    { ' + ', '.join(vals) + ' },')
        c.append('};')
        c.append('')
        c.extend([
            f'static int {pfx}_try_direct_output({pfx}_system_t *sys, uint8_t src_mod, uint16_t src_slot, int msg_id, const fsa_val_t *fields, int nfields) {{',
            f'    {idx_type} ridx = (src_mod < {PFX}_NUM_MODULES && msg_id >= 0 && msg_id < {max_msgs})',
            f'        ? {pfx}_mod_msg_route[src_mod][msg_id] : 0U;',
            f'    const {pfx}_route_entry_t re = {pfx}_route_tbl[ridx];',
            '    if (re.kind == 0U) {',
            '        if (sys->on_output) sys->on_output(sys->output_ctx, (int)re.dst, src_slot, fields, nfields);',
            '        return 1;',
            '    }',
            '    return 0;',
            '}',
            '',
        ])
    else:
        c.extend([
            f'static int {pfx}_try_direct_output({pfx}_system_t *sys, uint8_t src_mod, uint16_t src_slot, int msg_id, const fsa_val_t *fields, int nfields) {{',
            '    (void)sys; (void)src_mod; (void)src_slot; (void)msg_id; (void)fields; (void)nfields;',
            '    return 0;',
            '}',
            '',
        ])

    c.extend([
        f'static void {pfx}_drain_bus({pfx}_system_t *sys, int64_t now_ms) {{',
        f'    (void){pfx}_bytes_match;',
        '    (void)now_ms;',
        '    while (sys->bus_count > 0U) {',
        f'        const {pfx}_bus_item_t item = sys->bus[sys->bus_head];',
        f'        const {pfx}_bus_item_t *it = &item;',
        f'        sys->bus_head = (uint16_t)((sys->bus_head + 1U) % (uint16_t){PFX}_BUS_QUEUE_CAP);',
        '        sys->bus_count--;',
        '        if (it->in_arena) sys->arena_queued = 0U;',
    ])
    if max_msgs > 0:
        c.extend([
            f'        {idx_type} ridx = (it->src_mod < {PFX}_NUM_MODULES && it->msg_id >= 0 && it->msg_id < {max_msgs})',
            f'            ? {pfx}_mod_msg_route[it->src_mod][it->msg_id] : 0U;',
            f'        const {pfx}_route_entry_t re = {pfx}_route_tbl[ridx];',
            '        if (re.kind == 0U) {',
            '            if (sys->on_output) sys->on_output(sys->output_ctx, (int)re.dst, it->src_slot, it->fields, it->nfields);',
            '        } else if (re.kind == 1U) {',
            f'            (void){pfx}_step_mod(sys, (int)re.dst, 0, now_ms, (int)re.ev, re.nargs ? it->fields : NULL, (int)re.nargs);',
            '        }',
        ])
        if rbody_list:
            c.append('        else if (re.kind == 2U) {')
            c.append('            switch (re.dst) {')
            for rb_id, norm_body in enumerate(rbody_list):
                c.append(f'                case {rb_id}: {{')
                for ln in norm_body:
                    c.append('        ' + re.sub(r'__LBL_(\d+)__', lambda m: f'rb{rb_id}_L{m.group(1)}', ln))
                c.append('                    break;')
                c.append('                }')
            c.extend([
                '                default: break;',
                '            }',
                '        }',
            ])
    c.extend([
        '        if (it->pool_len > 0U) {',
        '            sys->bus_pool_used -= it->pool_len;',
        '            int found_next = 0;',
        '            for (uint16_t k = 0U; k < sys->bus_count; k++) {',
        f'                uint16_t bidx = (uint16_t)((sys->bus_head + k) % (uint16_t){PFX}_BUS_QUEUE_CAP);',
        '                if (sys->bus[bidx].pool_len > 0U) {',
        '                    sys->bus_pool_head = sys->bus[bidx].pool_off;',
        '                    found_next = 1;',
        '                    break;',
        '                }',
        '            }',
        '            if (!found_next) {',
        '                sys->bus_pool_head = 0U;',
        '                sys->bus_pool_tail = 0U;',
        '                sys->bus_pool_used = 0U;',
        '            }',
        '        }',
        '        if (!sys->arena_queued) {',
        '            sys->arena_used = 0U;',
        '            sys->arena_hr_ptr = NULL;',
        '            sys->arena_hr_len = 0U;',
        '            sys->arena_hr_avail = 0U;',
        '        }',
        '    }',
        '}',
        '',
    ])

    # Architecture hook helpers
    def _mod_enum(mid):
        return f'{PFX}_MOD_{_sanitize_ident(mid, upper=True)}'

    def emit_hook(kind, now_expr, indent='    '):
        if not hooks:
            return
        if kind == 'start':
            if hooks.get('port'):
                pm = hooks['port']
                c.append(f'{indent}(void){pfx}_step_mod(sys, {_mod_enum(pm)}, 0, {now_expr}, {_ev_enum_sym(modules[pm], hooks["port_start_ev"])}, NULL, 0);')
            if hooks.get('actor') and hooks.get('actor_start_ev'):
                am = hooks['actor']
                c.append(f'{indent}(void){pfx}_step_mod(sys, {_mod_enum(am)}, 0, {now_expr}, {_ev_enum_sym(modules[am], hooks["actor_start_ev"])}, NULL, 0);')
        elif kind == 'stop':
            if hooks.get('actor') and hooks.get('actor_stop_ev'):
                am = hooks['actor']
                c.append(f'{indent}(void){pfx}_step_mod(sys, {_mod_enum(am)}, 0, {now_expr}, {_ev_enum_sym(modules[am], hooks["actor_stop_ev"])}, NULL, 0);')
            if hooks.get('port') and hooks.get('port_stop_ev'):
                pm = hooks['port']
                c.append(f'{indent}(void){pfx}_step_mod(sys, {_mod_enum(pm)}, 0, {now_expr}, {_ev_enum_sym(modules[pm], hooks["port_stop_ev"])}, NULL, 0);')
        elif kind == 'rx_begin' and hooks.get('actor') and hooks.get('actor_post_rx_ev'):
            am = hooks['actor']
            c.append(f'{indent}(void){pfx}_step_mod(sys, {_mod_enum(am)}, 0, {now_expr}, {_ev_enum_sym(modules[am], hooks["actor_post_rx_ev"])}, NULL, 0);')
            if hooks.get('actor_dispatch_ev'):
                c.append(f'{indent}(void){pfx}_step_mod(sys, {_mod_enum(am)}, 0, {now_expr}, {_ev_enum_sym(modules[am], hooks["actor_dispatch_ev"])}, NULL, 0);')
        elif kind == 'api_begin' and hooks.get('actor') and hooks.get('actor_post_api_ev'):
            am = hooks['actor']
            c.append(f'{indent}(void){pfx}_step_mod(sys, {_mod_enum(am)}, 0, {now_expr}, {_ev_enum_sym(modules[am], hooks["actor_post_api_ev"])}, NULL, 0);')
            if hooks.get('actor_dispatch_ev'):
                c.append(f'{indent}(void){pfx}_step_mod(sys, {_mod_enum(am)}, 0, {now_expr}, {_ev_enum_sym(modules[am], hooks["actor_dispatch_ev"])}, NULL, 0);')
        elif kind == 'tick_begin' and hooks.get('actor') and hooks.get('actor_dispatch_ev'):
            am = hooks['actor']
            c.append(f'{indent}(void){pfx}_step_mod(sys, {_mod_enum(am)}, 0, {now_expr}, {_ev_enum_sym(modules[am], hooks["actor_dispatch_ev"])}, NULL, 0);')
        elif kind == 'end' and hooks.get('actor') and hooks.get('actor_complete_ev'):
            am = hooks['actor']
            c.append(f'{indent}(void){pfx}_step_mod(sys, {_mod_enum(am)}, 0, {now_expr}, {_ev_enum_sym(modules[am], hooks["actor_complete_ev"])}, NULL, 0);')

    # init / shutdown / tick / next_due_ms
    c.extend([
        f'int {pfx}_init({pfx}_system_t *sys, {pfx}_host_output_fn on_output, void *output_ctx) {{',
        '    if (!sys) return -FSA_ERR_INVALID_ARG;',
        '    memset(sys, 0, sizeof(*sys));',
        '    sys->on_output = on_output;',
        '    sys->output_ctx = output_ctx;',
    ])
    for mid in mod_order:
        mp = modules[mid]
        if mp['optional']:
            c.append(f'#if {_en_mac(mid)}')
        c.append(f'    for (int i = 0; i < {_cap_mac(mid)}; i++) {{')
        c.append(f'        int rc = {mp["prefix"]}_init(&sys->m_{mid}[i]);')
        c.append('        if (rc != FSA_OK) return rc;')
        c.append('    }')
        if mp['optional']:
            c.append('#endif')
    emit_hook('start', '0')
    c.extend([
        f'    {pfx}_drain_bus(sys, 0);',
        '    sys->initialized = 1;',
        '    return FSA_OK;',
        '}',
        '',
        f'int {pfx}_shutdown({pfx}_system_t *sys, int64_t now_ms) {{',
        '    if (!sys || !sys->initialized) return -FSA_ERR_INVALID_ARG;',
    ])
    emit_hook('stop', 'now_ms')
    c.extend([
        f'    {pfx}_drain_bus(sys, now_ms);',
        '    sys->initialized = 0;',
        '    return FSA_OK;',
        '}',
        '',
        f'int64_t {pfx}_next_due_ms(const {pfx}_system_t *sys) {{',
        '    if (!sys) return -1;',
        '    int64_t best = -1;',
    ])
    for mid in mod_order:
        mp = modules[mid]
        if not mp['model']['timers']:
            continue
        if mp['optional']:
            c.append(f'#if {_en_mac(mid)}')
        c.append(f'    for (int i = 0; i < {_cap_mac(mid)}; i++) {{')
        c.append(f'        int64_t d = {mp["prefix"]}_next_due_ms(&sys->m_{mid}[i]);')
        c.append('        if (d >= 0 && (best < 0 || d < best)) best = d;')
        c.append('    }')
        if mp['optional']:
            c.append('#endif')
    c.extend([
        '    return best;',
        '}',
        '',
        f'int {pfx}_tick({pfx}_system_t *sys, int64_t now_ms) {{',
        '    if (!sys) return -FSA_ERR_INVALID_ARG;',
    ])
    c.append(f'#if {PFX}_ENABLE_ACTOR_HOOKS')
    emit_hook('tick_begin', 'now_ms')
    c.append('#endif')
    c.extend([
        '    int steps = 0;',
        '    for (;;) {',
        '        int progressed = 0;',
    ])
    for mid in mod_order:
        mp = modules[mid]
        if not mp['model']['timers']:
            continue
        mod_enum = f'{PFX}_MOD_{_sanitize_ident(mid, upper=True)}'
        if mp['optional']:
            c.append(f'#if {_en_mac(mid)}')
        c.append(f'        for (int i = 0; i < {_cap_mac(mid)}; i++) {{')
        c.append(f'            int64_t d = {mp["prefix"]}_next_due_ms(&sys->m_{mid}[i]);')
        c.append('            if (d >= 0 && d <= now_ms) {')
        c.append(f'                fsa_arena_t arena = fsa_arena_make(sys->shared_arena_buf, (uint32_t){PFX}_SHARED_ARENA_CAP);')
        c.append('                arena.used = sys->arena_used;')
        c.append('                arena.no_retain = 1U;')
        c.append(f'                {pfx}_emit_ctx_t ec = {{ sys, (uint8_t){mod_enum}, (uint16_t)i, NULL }};')
        c.append(f'                int rc = {mp["prefix"]}_tick_one_ws(&sys->m_{mid}[i], now_ms, {pfx}_on_mod_emit, &ec, &arena, &sys->shared_saved.{mid}, NULL);')
        c.append('                if (rc < 0) return rc;')
        c.append('                if (rc > 0) { progressed = 1; steps++; }')
        c.append('            }')
        c.append('        }')
        if mp['optional']:
            c.append('#endif')
    c.extend([
        f'        {pfx}_drain_bus(sys, now_ms);',
        '        if (!progressed || steps >= 4096) break;',
        '    }',
    ])
    c.append(f'#if {PFX}_ENABLE_ACTOR_HOOKS')
    emit_hook('end', 'now_ms')
    c.append('#endif')
    c.extend([
        '    return FSA_OK;',
        '}',
        '',
    ])

    # Entrypoint dispatcher
    c.extend([
        f'int {pfx}_run_ep({pfx}_system_t *sys, int64_t now_ms, int hook_kind, '
        f'int mod_id, int slot, int event, const fsa_val_t *args, int nargs) {{',
        '    if (!sys) return -FSA_ERR_INVALID_ARG;',
        '    (void)hook_kind;',
    ])
    if hooks.get('actor'):
        c.append(f'#if {PFX}_ENABLE_ACTOR_HOOKS')
        c.append('    if (hook_kind == 1) {')
        emit_hook('rx_begin', 'now_ms', '        ')
        c.append('    } else if (hook_kind == 2) {')
        emit_hook('api_begin', 'now_ms', '        ')
        c.append('    }')
        c.append('#endif')
    c.extend([
        f'    int rc = {pfx}_step_mod(sys, mod_id, slot, now_ms, event, args, nargs);',
        f'    if (rc == FSA_OK) {pfx}_drain_bus(sys, now_ms);',
        '    else if (!sys->arena_queued) {',
        '        sys->arena_used = 0U;',
        '        sys->arena_hr_ptr = NULL;',
        '        sys->arena_hr_len = 0U;',
        '        sys->arena_hr_avail = 0U;',
        '    }',
    ])
    if hooks.get('actor'):
        c.append(f'#if {PFX}_ENABLE_ACTOR_HOOKS')
        c.append('    if (hook_kind != 0) {')
        emit_hook('end', 'now_ms', '        ')
        c.append('    }')
        c.append('#endif')
    c.extend([
        '    return rc;',
        '}',
        '',
    ])

    return '\n'.join(h), '\n'.join(c), modules, mod_order


def generate_system(recipe_file, out_dir, *, prefix=None, fast_dispatch=True, debug_names=False,
                    bounds_cert_file=None, nfr_file=None, formal_framework_file=None):
    recipe_file = Path(recipe_file).resolve()
    out_dir = Path(out_dir).resolve()
    if out_dir.exists():
        raise ValueError(f'Fresh output directory required: {out_dir}')
    recipe = json.loads(recipe_file.read_text(encoding='utf-8'))

    bounds_cert = None
    bounds_cert_sha = None
    elision_enabled = True
    headroom_override = None
    if nfr_file is not None:
        from .nfr_spec import load_nfr_spec
        nfr_data, _, _, _ = load_nfr_spec(Path(nfr_file))
        ctrls = nfr_data.get('codegen_controls', {})
        if 'fast_dispatch' in ctrls:
            fast_dispatch = bool(ctrls['fast_dispatch'])
        if 'proof_carrying_elision' in ctrls:
            elision_enabled = bool(ctrls['proof_carrying_elision'])
        if 'concat_headroom_bytes' in ctrls:
            headroom_override = int(ctrls['concat_headroom_bytes'])

    if bounds_cert_file is not None and elision_enabled:
        bpath = Path(bounds_cert_file).resolve()
        bounds_cert = json.loads(bpath.read_text(encoding='utf-8'))
        verify_bounds_cert(bounds_cert, recipe_file, formal_framework_json=formal_framework_file)
        bounds_cert_sha = _sha256(bpath)

    sys_pfx = (prefix or recipe.get('system_name', 'fsa_system')).lower()
    h_text, c_text, modules, mod_order = render_system(
        recipe, recipe_file.parent, prefix=sys_pfx,
        fast_dispatch=fast_dispatch, debug_names=debug_names,
    )
    if headroom_override is not None and headroom_override != 64:
        marker = '#include "fsa_lib_runtime.h"'
        hr_block = (
            '#ifndef FSA_CONCAT_HEADROOM\n'
            f'#define FSA_CONCAT_HEADROOM {headroom_override}U\n'
            '#endif\n'
            + marker
        )
        h_text = h_text.replace(marker, hr_block, 1)
    out_dir.mkdir(parents=True, exist_ok=True)

    outputs = {}
    rt_bytes = (HERE / 'codegen_lib_runtime.h').read_bytes()
    (out_dir / 'fsa_lib_runtime.h').write_bytes(rt_bytes)
    outputs['fsa_lib_runtime.h'] = _sha256(out_dir / 'fsa_lib_runtime.h')

    config_header = recipe.get('config_header')
    mod_meta = {}
    elision_details = {}
    total_elided = 0
    for mid in mod_order:
        mp = modules[mid]
        vbounds, vinvs = ({}, {})
        if bounds_cert is not None:
            vbounds, vinvs = cert_var_bounds_for_module(bounds_cert, mid)
        mh, mc, meta = codegen_lib.render(
            mp['model'], prefix=mp['prefix'], byte_cap=mp['byte_cap'],
            arena_cap=mp['arena_cap'], fast_dispatch=fast_dispatch, debug_names=debug_names,
            shared_runtime=True, byte_var_caps=mp['byte_var_caps'],
            config_header=config_header,
            cert_var_bounds=vbounds or None,
            cert_invariants=vinvs or None,
        )
        (out_dir / f'{mp["prefix"]}.h').write_text(mh, encoding='utf-8')
        (out_dir / f'{mp["prefix"]}.c').write_text(mc, encoding='utf-8')
        outputs[f'{mp["prefix"]}.h'] = _sha256(out_dir / f'{mp["prefix"]}.h')
        outputs[f'{mp["prefix"]}.c'] = _sha256(out_dir / f'{mp["prefix"]}.c')
        entry = {
            'model': mp['model_rel'],
            'model_sha256': mp['sha256'],
            'prefix': mp['prefix'],
            'capacity': mp['capacity'],
            'byte_pool_bytes': meta['byte_pool_bytes'],
            'rules': meta['rules'],
            'shared_helpers': meta['shared_helpers'],
        }
        if bounds_cert is not None:
            entry['proof_elided_ops'] = meta['proof_elided_ops']
            total_elided += meta['proof_elided_ops']
            if meta['elisions']:
                elision_details[mid] = meta['elisions']
        mod_meta[mid] = entry

    (out_dir / f'{sys_pfx}.h').write_text(h_text, encoding='utf-8')
    (out_dir / f'{sys_pfx}.c').write_text(c_text, encoding='utf-8')
    outputs[f'{sys_pfx}.h'] = _sha256(out_dir / f'{sys_pfx}.h')
    outputs[f'{sys_pfx}.c'] = _sha256(out_dir / f'{sys_pfx}.c')

    manifest = {
        'schema': SCHEMA,
        'system_prefix': sys_pfx,
        'recipe': str(recipe_file.name),
        'recipe_sha256': _sha256(recipe_file),
        'fast_dispatch': bool(fast_dispatch),
        'modules': mod_meta,
        'outputs': outputs,
    }
    if bounds_cert_sha is not None:
        manifest['bounds_cert_sha256'] = bounds_cert_sha
        manifest['proof_elided_ops_total'] = total_elided
        manifest['elision_report'] = elision_details
    (out_dir / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n', encoding='utf-8')
    return manifest


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('recipe', type=Path)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--prefix', default=None)
    grp = p.add_mutually_exclusive_group()
    grp.add_argument('--fast-dispatch', action='store_true')
    grp.add_argument('--strict-dispatch', action='store_true')
    p.add_argument('--debug-names', action='store_true')
    p.add_argument('--bounds-cert', type=Path, default=None)
    p.add_argument('--nfr', type=Path, default=None)
    p.add_argument('--formal-framework', type=Path, default=None)
    a = p.parse_args(argv)
    fast = not a.strict_dispatch
    try:
        res = generate_system(
            a.recipe, a.out, prefix=a.prefix,
            fast_dispatch=fast, debug_names=a.debug_names,
            bounds_cert_file=a.bounds_cert, nfr_file=a.nfr,
            formal_framework_file=a.formal_framework,
        )
        print(json.dumps(res))
        return 0
    except (ValueError, OSError, json.JSONDecodeError, Unsupported) as exc:
        print(json.dumps({'status': 'rejected', 'reason': str(exc)}), file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
