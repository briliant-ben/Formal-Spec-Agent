"""Tests for fsa-nfr-v1 dual-spec verification and Lean proof-carrying check elision."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from formal_spec_agent import ir_builder as B
from formal_spec_agent.codegen_lib import render as render_lib
from formal_spec_agent.lean_bounds_cert import (
    build_bounds_cert,
    cert_var_bounds_for_module,
    verify_bounds_cert,
)
from formal_spec_agent.nfr_static import check_nfr
from formal_spec_agent.system_codegen import generate_system


def _make_sample_models(root: Path):
    m_tx = {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'mini-tx',
        'scope': {'terminal_states': []},
        'states': ['IDLE'],
        'initial_state': 'IDLE',
        'requirements': {'R1': {'source': 'spec.md', 'interpretation': 'sample tx'}},
        'variables': {
            'cfg_max': {'type': 'int', 'initial': 1024},
            'counter': {'type': 'int', 'initial': 0},
            'buf': {'type': 'bytes', 'initial': []},
            'tmp_ev_mut': {'type': 'int', 'initial': 0},
        },
        'events': {
            'send': {'origin': 'application', 'fields': {'data': 'bytes', 'delta': 'int'}},
        },
        'messages': {
            'ip_tx': {'fields': {'payload': 'bytes'}},
        },
        'timers': {},
        'transitions': [
            {
                'id': 'TX.SEND',
                'from': 'IDLE',
                'to': 'IDLE',
                'event': 'send',
                'requirements': ['R1'],
                'guard': B.and_(
                    B.le_(B.b_len(B.var('buf')), B.var('cfg_max')),
                    B.le_(B.b_len(B.ev('data')), 1400),
                ),
                'actions': [
                    # `counter` is only incremented (unbounded via `add` unless cert-bounded: 0..1000)
                    B.act_set('counter', B.ite_(B.le_(B.var('counter'), 999), B.add_(B.var('counter'), 1), 0)),
                    # `tmp_ev_mut` is mutated by unbounded event field THEN read later -> MUST be elision_safe=False!
                    B.act_set('tmp_ev_mut', B.ev('delta')),
                    B.act_set('buf', B.var('buf')),
                    B.act_emit(
                        'ip_tx',
                        payload=B.b_concat(
                            B.pack16be(B.add_(B.var('tmp_ev_mut'), 1)),
                            B.pack16be(8),
                            B.ev('data'),
                        ),
                    ),
                ],
            }
        ],
        'invariants': [
            {
                'id': 'INV.BOUNDS',
                'requirements': ['R1'],
                'assert': B.and_(
                    B.ge_(B.var('cfg_max'), 256),
                    B.le_(B.var('cfg_max'), 4096),
                    B.ge_(B.var('counter'), 0),
                    B.le_(B.var('counter'), 1000),
                    B.ge_(B.var('tmp_ev_mut'), 0),
                    B.le_(B.var('tmp_ev_mut'), 100),
                    B.le_(B.b_len(B.var('buf')), 4096),
                ),
            }
        ],
    }

    m_l2 = {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'mini-l2',
        'scope': {'terminal_states': []},
        'states': ['UP'],
        'initial_state': 'UP',
        'requirements': {'R2': {'source': 'spec.md', 'interpretation': 'sample l2'}},
        'variables': {
            'mac': {'type': 'bytes', 'initial': [1, 2, 3, 4, 5, 6]},
        },
        'events': {
            'l3_tx': {'origin': 'application', 'fields': {'payload': 'bytes'}},
        },
        'messages': {
            'wire_tx': {'fields': {'frame': 'bytes'}},
        },
        'timers': {},
        'transitions': [
            {
                'id': 'L2.TX',
                'from': 'UP',
                'to': 'UP',
                'event': 'l3_tx',
                'requirements': ['R2'],
                'guard': B.le_(B.b_len(B.ev('payload')), 1500),
                'actions': [
                    B.act_emit(
                        'wire_tx',
                        frame=B.b_concat(
                            B.var('mac'),
                            B.bytes_lit([0x08, 0x00]),
                            B.ev('payload'),
                        ),
                    )
                ],
            }
        ],
        'invariants': [
            {
                'id': 'INV.MAC',
                'requirements': ['R2'],
                'assert': B.eq_(B.b_len(B.var('mac')), 6),
            }
        ],
    }

    (root / 'models').mkdir(parents=True, exist_ok=True)
    (root / 'models/mini_tx.json').write_text(json.dumps(m_tx, indent=2), encoding='utf-8')
    (root / 'models/mini_l2.json').write_text(json.dumps(m_l2, indent=2), encoding='utf-8')

    recipe = {
        'schema': 'fsa-system-v1',
        'system_name': 'mini_sys',
        'bus_queue_cap': 8,
        'bus_byte_cap': 2048,
        'bus_pool_bytes': 8192,
        'modules': {
            'mini_tx': {
                'model': 'models/mini_tx.json',
                'prefix': 'fsa_mtx',
                'capacity': 1,
                'byte_cap': 4096,
                'arena_cap': 8192,
                'byte_var_caps': {'buf': 4096},
            },
            'mini_l2': {
                'model': 'models/mini_l2.json',
                'prefix': 'fsa_ml2',
                'capacity': 1,
                'byte_cap': 2048,
                'arena_cap': 8192,
                'byte_var_caps': {'mac': 6},
            },
        },
        'host_outputs': ['WIRE_TX'],
        'routes': {
            'mini_tx.ip_tx': {'kind': 'singleton', 'target': 'mini_l2', 'event': 'l3_tx', 'args': [{'from_field': 'payload'}]},
            'mini_l2.wire_tx': {'kind': 'host_out', 'out_id': 'WIRE_TX'},
        },
        'entrypoints': [
            {
                'name': 'send',
                'target': 'mini_tx',
                'event': 'send',
                'slot_mode': 'singleton',
                'params': [{'name': 'data', 'type': 'bytes'}, {'name': 'delta', 'type': 'int'}],
            },
        ],
    }
    recipe_path = root / 'system.json'
    recipe_path.write_text(json.dumps(recipe, indent=2), encoding='utf-8')

    nfr = {
        'schema': 'fsa-nfr-v1',
        'profile': 'standard',
        'target': 'test-target',
        'system_recipe': 'system.json',
        'params': {'mini_tx.cfg_max': 1024},
        'codegen_controls': {
            'opt_level': '-Os',
            'fast_dispatch': True,
            'sync_dispatch': True,
            'concat_headroom_bytes': 64,
            'proof_carrying_elision': True,
            'strict_keeps_all_checks': True,
        },
        'static_contracts': {
            'zero_dynamic_alloc': True,
            'max_system_ram_bytes': 65536,
            'prove_byte_var_caps_from_lean': True,
            'prove_arena_cap_sufficient': True,
            'max_bus_dag_depth': 8,
            'max_sync_call_depth': 4,
            'max_sync_stack_bytes': 4096,
            'hot_paths': [
                {
                    'id': 'fast_tx',
                    'route': ['mini_tx.ip_tx', 'mini_l2.wire_tx'],
                    'max_full_packet_copies': 1,
                    'require_headroom_prepend': True,
                    'require_direct_output': True,
                    'require_arena_handoff': True,
                }
            ],
        },
    }
    nfr_path = root / 'standard.nfr.json'
    nfr_path.write_text(json.dumps(nfr, indent=2), encoding='utf-8')
    return recipe_path, nfr_path, recipe, nfr, m_tx


class NfrAndElisionTests(unittest.TestCase):
    def test_stage1_stage2_nfr_pass_and_negative_mutations(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            recipe_path, nfr_path, recipe, nfr, _ = _make_sample_models(root)
            rep = check_nfr(nfr_path)
            self.assertEqual(rep['status'], 'pass', rep)
            self.assertEqual(rep['stage1_param_bounds']['params_checked'], 1)
            self.assertEqual(rep['stage2_static_contracts']['hot_paths']['hot_paths'][0]['full_packet_copies'], 1)

            # Negative 1: param out of Lean-proven interval [256, 4096]
            bad_nfr = dict(nfr, params={'mini_tx.cfg_max': 8192})
            bad_path = root / 'bad_param.nfr.json'
            bad_path.write_text(json.dumps(bad_nfr), encoding='utf-8')
            self.assertEqual(check_nfr(bad_path)['status'], 'fail')

            # Negative 2: byte_var_caps too small for Lean invariant, AND > byte_cap
            bad_recipe = json.loads(json.dumps(recipe))
            bad_recipe['modules']['mini_l2']['byte_var_caps']['mac'] = 4
            recipe_path.write_text(json.dumps(bad_recipe), encoding='utf-8')
            rep2 = check_nfr(nfr_path)
            self.assertEqual(rep2['status'], 'fail')
            self.assertEqual(rep2['stage2_static_contracts']['byte_var_caps']['status'], 'fail')

            bad_recipe = json.loads(json.dumps(recipe))
            bad_recipe['modules']['mini_tx']['byte_var_caps']['buf'] = 8192
            recipe_path.write_text(json.dumps(bad_recipe), encoding='utf-8')
            rep2b = check_nfr(nfr_path)
            self.assertEqual(rep2b['status'], 'fail')
            self.assertEqual(rep2b['stage2_static_contracts']['byte_var_caps']['status'], 'fail')

            # Negative 3: undersized arena_cap
            bad_recipe = json.loads(json.dumps(recipe))
            bad_recipe['modules']['mini_tx']['arena_cap'] = 512
            recipe_path.write_text(json.dumps(bad_recipe), encoding='utf-8')
            rep3 = check_nfr(nfr_path)
            self.assertEqual(rep3['status'], 'fail')
            self.assertEqual(rep3['stage2_static_contracts']['arena_cap']['status'], 'fail')

            # Negative 4: extra full copy on hot path (downstream concatenation does not preserve event payload at tail)
            recipe_path.write_text(json.dumps(recipe), encoding='utf-8')
            l2_path = root / 'models/mini_l2.json'
            m_l2 = json.loads(l2_path.read_text(encoding='utf-8'))
            # Make prefix > 64 bytes so headroom cannot prepend in-place
            m_l2['transitions'][0]['actions'][0] = B.act_emit(
                'wire_tx',
                frame=B.b_concat(B.bytes_lit([0xAA] * 70), B.ev('payload')),
            )
            l2_path.write_text(json.dumps(m_l2), encoding='utf-8')
            rep4 = check_nfr(nfr_path)
            self.assertEqual(rep4['status'], 'fail')
            self.assertEqual(rep4['stage2_static_contracts']['hot_paths']['status'], 'fail')

    def test_bounds_cert_mid_transition_filter_and_dual_mode_elision(self):
        cc = shutil.which('cc')
        self.assertIsNotNone(cc)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            recipe_path, nfr_path, _, _, m_tx = _make_sample_models(root)
            cert = build_bounds_cert(recipe_path)
            verify_bounds_cert(cert, recipe_path)

            # `counter` (never dirty mid-rule) must be elision_safe=True;
            # `tmp_ev_mut` (assigned unbounded `ev.delta` then read in `tmp_ev_mut + 1`) MUST be elision_safe=False!
            ib = cert['modules']['mini_tx']['int_bounds']
            self.assertTrue(ib['counter']['elision_safe'])
            self.assertEqual(ib['counter']['lo'], 0)
            self.assertEqual(ib['counter']['hi'], 1000)
            self.assertFalse(ib['tmp_ev_mut']['elision_safe'])

            # Without cert -> byte-for-byte unaffected (no fsa_rt_add_cert)
            _, c_nocert, meta_nocert = render_lib(m_tx, prefix='fsa_mtx')
            self.assertEqual(meta_nocert['proof_elided_ops'], 0)
            self.assertNotIn('fsa_rt_add_cert', c_nocert)

            # With cert -> `counter + 1` becomes fsa_rt_add_cert, `tmp_ev_mut + 1` stays checked fsa_rt_add
            vb, vi = cert_var_bounds_for_module(cert, 'mini_tx')
            _, c_cert, meta_cert = render_lib(m_tx, prefix='fsa_mtx', cert_var_bounds=vb, cert_invariants=vi)
            self.assertGreaterEqual(meta_cert['proof_elided_ops'], 1)
            self.assertIn('fsa_rt_add_cert', c_cert)
            self.assertIn('fsa_rt_add(', c_cert)

            cert_path = root / 'bounds-cert.json'
            cert_path.write_text(json.dumps(cert, indent=2), encoding='utf-8')
            sys_out = root / 'gen_sys'
            manifest = generate_system(recipe_path, sys_out, bounds_cert_file=cert_path, nfr_file=nfr_path)
            self.assertGreaterEqual(manifest['proof_elided_ops_total'], 1)
            self.assertEqual(manifest['bounds_cert_sha256'], verify_bounds_cert(cert, recipe_path) and manifest['bounds_cert_sha256'])

            # Compile generated system in BOTH release (FSA_STRICT=0) and strict (FSA_STRICT=1) modes
            driver = root / 'drv.c'
            driver.write_text(
                '#include "mini_sys.h"\n'
                '#include <stdio.h>\n'
                'static int out_cnt = 0;\n'
                'static uint16_t last_len = 0;\n'
                'static void on_out(void *ctx, int out_id, uint16_t slot, const fsa_val_t *f, int n) {\n'
                '    (void)ctx; (void)slot;\n'
                '    if (out_id == MINI_SYS_OUT_WIRE_TX && n == 1 && f[0].kind == FSA_KIND_BYTES) {\n'
                '        out_cnt++; last_len = f[0].bytes.len;\n'
                '    }\n'
                '}\n'
                'int main(void) {\n'
                '    static mini_sys_system_t sys;\n'
                '    mini_sys_init(&sys, on_out, NULL);\n'
                '    uint8_t payload[64] = {1,2,3,4};\n'
                '    int rc1 = mini_sys_send(&sys, 10, payload, (uint16_t)sizeof(payload), 5);\n'
                '    long long c1 = (long long)sys.m_mini_tx[0].v[1];\n'
                '    int rc2 = mini_sys_send(&sys, 11, payload, (uint16_t)sizeof(payload), INT64_MAX);\n'
                '    printf("%d %d %d %u %lld\\n", rc1, rc2, out_cnt, (unsigned)last_len, c1);\n'
                '    return 0;\n'
                '}\n',
                encoding='utf-8',
            )
            srcs = [str(sys_out / 'fsa_mtx.c'), str(sys_out / 'fsa_ml2.c'), str(sys_out / 'mini_sys.c'), str(driver)]
            outs = {}
            for mode in ('release', 'strict'):
                exe = root / f'drv_{mode}'
                extra = ['-DFSA_STRICT=1'] if mode == 'strict' else []
                subprocess.run(
                    [cc, '-std=c99', '-Wall', '-Wextra', '-Werror', '-O2', *extra, f'-I{sys_out}', *srcs, '-o', str(exe)],
                    check=True,
                )
                outs[mode] = subprocess.check_output([str(exe)], text=True).strip()
            # Identical output AND overflowing `tmp_ev_mut + 1` still caught as error in BOTH release and strict!
            self.assertEqual(outs['release'], outs['strict'])
            self.assertEqual(outs['release'], '0 -1 1 76 1')

    def test_conditional_bvar_append_lowers_to_guarded_in_place(self):
        m = {
            'ir_version': '0.6',
            'semantics': 'flat-efsm-atomic-ordered-v1',
            'protocol': 'cond-bvar',
            'scope': {'terminal_states': []},
            'states': ['S0'],
            'initial_state': 'S0',
            'requirements': {'R1': {'source': 's', 'interpretation': 'cond append'}},
            'variables': {'buf': {'type': 'bytes', 'initial': []}},
            'events': {'go': {'origin': 'application', 'fields': {'hit': 'bool', 'data': 'bytes'}}},
            'messages': {},
            'timers': {},
            'transitions': [
                {
                    'id': 'C.GO',
                    'from': 'S0',
                    'to': 'S0',
                    'event': 'go',
                    'requirements': ['R1'],
                    'guard': True,
                    'actions': [
                        B.act_set(
                            'buf',
                            B.ite_(
                                B.ev('hit'),
                                B.b_slice(B.b_concat(B.var('buf'), B.ev('data')), 0, 128),
                                B.var('buf'),
                            ),
                        )
                    ],
                }
            ],
            'invariants': [
                {'id': 'INV.BUF', 'requirements': ['R1'], 'assert': B.le_(B.b_len(B.var('buf')), 128)}
            ],
        }
        _, c_txt, _ = render_lib(m, prefix='fsa_cb')
        self.assertIn('fsa_rt_bvar_append(', c_txt)
        self.assertNotIn('fsa_rt_cat(', c_txt)


if __name__ == '__main__':
    unittest.main()
