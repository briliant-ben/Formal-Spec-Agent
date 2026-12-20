"""M0 unit tests for Clang-AST C99 frontend and independent TV coverage inventory."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import tempfile
import unittest

from formal_spec_agent import ir_builder as B
from formal_spec_agent.system_codegen import generate_system
from formal_spec_agent.tv_c_frontend import TVFrontendError, parse_c_module, parse_runtime_subset_defs
from formal_spec_agent.tv_inventory import build_inventory, render_summary_md


def _make_mini_scalar_system(root: Path) -> tuple[Path, Path]:
    model = {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'mini-counter',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['IDLE', 'ON'],
        'initial_state': 'IDLE',
        'requirements': {'REQ.MC': {'source': 'test', 'interpretation': 'mini counter'}},
        'variables': {'cnt': {'type': 'int', 'initial': 0}},
        'events': {
            'start': {'origin': 'application', 'fields': {}},
            'inc': {'origin': 'application', 'fields': {}},
        },
        'messages': {},
        'timers': {},
        'transitions': [
            {
                'id': 'R.START', 'from': 'IDLE', 'to': 'ON', 'event': 'start',
                'guard': True, 'actions': [], 'requirements': ['REQ.MC'],
            },
            {
                'id': 'R.INC', 'from': 'ON', 'to': 'ON', 'event': 'inc',
                'guard': B.lt_(B.var('cnt'), 4),
                'actions': [B.act_set('cnt', B.add_(B.var('cnt'), 1))],
                'requirements': ['REQ.MC'],
            },
        ],
        'invariants': [
            {
                'id': 'INV.CNT',
                'assert': B.and_(B.ge_(B.var('cnt'), 0), B.le_(B.var('cnt'), 4)),
                'requirements': ['REQ.MC'],
            },
        ],
    }
    mpath = root / 'mini_counter.json'
    mpath.write_text(json.dumps(model, indent=2) + '\n', encoding='utf-8')
    recipe = {
        'schema': 'fsa-system-v1',
        'system_prefix': 'mini_sys',
        'modules': {
            'mini_counter': {
                'model': 'mini_counter.json',
                'prefix': 'fsa_mc',
                'capacity': 1,
            },
        },
        'entrypoints': [
            {'name': 'start', 'target': 'mini_counter', 'event': 'start', 'slot_mode': 'singleton', 'params': []},
        ],
        'routes': {},
    }
    rpath = root / 'mini-system.json'
    rpath.write_text(json.dumps(recipe, indent=2) + '\n', encoding='utf-8')
    out = root / 'gen'
    generate_system(rpath, out)
    return rpath, out


@unittest.skipUnless(shutil.which('clang'), 'clang required for M0 TV frontend tests')
class TVM0Tests(unittest.TestCase):
    def test_frontend_parses_scalar_module_and_runtime_strict_and_fast(self):
        with tempfile.TemporaryDirectory(prefix='tv-m0-') as tmp:
            root = Path(tmp)
            _, gen = _make_mini_scalar_system(root)
            c_file = gen / 'fsa_mc.c'

            fast = parse_c_module(
                c_file,
                include_dirs=[gen],
                defines=['FSA_SYSTEM_MODULE=1'],
                require_scalar_subset=True,
            )
            self.assertTrue(fast['is_scalar_subset'])
            self.assertEqual(fast['build_config']['macros']['FSA_MC_ATOMIC_ROLLBACK'], 0)
            self.assertEqual(fast['build_config']['macros']['FSA_MC_CHECK_INVARIANTS'], 0)
            self.assertEqual(len(fast['parsed_bodies']['eval_guard']['guards']), 2)
            self.assertEqual(len(fast['parsed_bodies']['run_action']['actions']), 2)
            self.assertEqual(fast['dispatch_info']['next_due_ms_const'], -1)
            self.assertTrue(fast['headers'])

            strict = parse_c_module(
                c_file,
                include_dirs=[gen],
                defines=['FSA_SYSTEM_MODULE=1', 'FSA_STRICT=1'],
                require_scalar_subset=True,
            )
            self.assertEqual(strict['build_config']['macros']['FSA_MC_ATOMIC_ROLLBACK'], 1)
            self.assertEqual(strict['build_config']['macros']['FSA_MC_CHECK_CONFLICTS'], 1)
            self.assertEqual(strict['build_config']['macros']['FSA_MC_CHECK_INVARIANTS'], 1)

            rt = parse_runtime_subset_defs(gen / 'fsa_lib_runtime.h', include_dirs=[gen])
            for fn in ('fsa_add', 'fsa_sub', 'fsa_rt_add', 'fsa_rt_sub', 'fsa_norm_event_args'):
                self.assertIn(fn, rt['functions'])

    def test_frontend_rejects_unknown_callee(self):
        with tempfile.TemporaryDirectory(prefix='tv-m0-bad-') as tmp:
            root = Path(tmp)
            _, gen = _make_mini_scalar_system(root)
            c_file = gen / 'fsa_mc.c'
            txt = c_file.read_text(encoding='utf-8')
            mutated = txt.replace(
                'm->v[0] = fsa_rt_add(rt, m->v[0], INT64_C(1));',
                'extern void mystery_fn(void); mystery_fn(); m->v[0] = fsa_rt_add(rt, m->v[0], INT64_C(1));',
            )
            c_file.write_text(mutated, encoding='utf-8')
            with self.assertRaises(TVFrontendError):
                parse_c_module(c_file, include_dirs=[gen], defines=['FSA_SYSTEM_MODULE=1'])

    def test_inventory_reports_unverified_and_counts_cert_calls_independently(self):
        with tempfile.TemporaryDirectory(prefix='tv-m0-inv-') as tmp:
            root = Path(tmp)
            rpath, gen = _make_mini_scalar_system(root)
            c_file = gen / 'fsa_mc.c'
            # Replace fsa_rt_add with fsa_rt_add_cert in actual C without updating manifest.json.
            c_file.write_text(c_file.read_text(encoding='utf-8').replace('fsa_rt_add(', 'fsa_rt_add_cert('), encoding='utf-8')
            rep = build_inventory(rpath, gen)
            self.assertEqual(rep['status'], 'unverified')
            self.assertEqual(rep['denominator_modules'], 1)
            self.assertEqual(rep['denominator_rules'], 2)
            self.assertEqual(rep['cert_calls_actual_c_total'], 1)
            self.assertEqual(rep['cert_calls_manifest_total'], 0)
            self.assertEqual(rep['bucket_counts']['not_run'], 1)
            md = render_summary_md(rep)
            self.assertIn('unverified', md)
            self.assertIn('mini_counter', md)


if __name__ == '__main__':
    unittest.main()
