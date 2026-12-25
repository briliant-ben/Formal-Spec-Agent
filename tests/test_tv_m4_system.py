"""M4 tests for generic `fsa-system-v1` system composition translation validation."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import unittest

from formal_spec_agent import ir_builder as B, system_codegen
from formal_spec_agent.tv_system_check import TVSystemCheckError, run_system_tv_check
from formal_spec_agent.tv_system_frontend import TVSystemFrontendError


def _save_json(obj: dict, path: Path) -> None:
    path.write_text(json.dumps(obj, indent=2) + '\n', encoding='utf-8')


def _make_synthetic_system(root: Path) -> tuple[Path, Path, Path]:
    """Generate a self-contained 3-module `fsa-system-v1` C99 system (zero TCP/IP dependency)."""
    mod_a = {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'syn-a',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['READY'],
        'initial_state': 'READY',
        'requirements': {'REQ.A': {'source': 'test', 'interpretation': 'producer'}},
        'variables': {'cnt': {'type': 'int', 'initial': 0}},
        'events': {'a.send': {'origin': 'application', 'fields': {'x': 'int', 'y': 'int'}}},
        'messages': {
            'to_b': {'fields': {'x': 'int', 'y': 'int'}},
            'to_out': {'fields': {'x': 'int'}},
        },
        'timers': {},
        'transitions': [
            {
                'id': 'A.SEND',
                'from': 'READY',
                'to': 'READY',
                'event': 'a.send',
                'guard': B.ge_(B.ev('x'), 0),
                'actions': [
                    B.act_emit('to_b', x=B.ev('x'), y=B.ev('y')),
                    B.act_emit('to_out', x=B.ev('x')),
                ],
                'requirements': ['REQ.A'],
            },
        ],
        'invariants': [{'id': 'A.NONNEG', 'assert': B.ge_(B.var('cnt'), 0), 'requirements': ['REQ.A']}],
    }
    mod_b = {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'syn-b',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['IDLE'],
        'initial_state': 'IDLE',
        'requirements': {'REQ.B': {'source': 'test', 'interpretation': 'router'}},
        'variables': {'tag': {'type': 'int', 'initial': 0}},
        'events': {'b.in': {'origin': 'network', 'fields': {'x': 'int', 'y': 'int'}}},
        'messages': {'to_c': {'fields': {'val': 'int'}}},
        'timers': {},
        'transitions': [
            {
                'id': 'B.FWD',
                'from': 'IDLE',
                'to': 'IDLE',
                'event': 'b.in',
                'guard': True,
                'actions': [B.act_emit('to_c', val=B.ev('y'))],
                'requirements': ['REQ.B'],
            },
        ],
        'invariants': [{'id': 'B.NONNEG', 'assert': B.ge_(B.var('tag'), 0), 'requirements': ['REQ.B']}],
    }
    mod_c = {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'syn-c',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['SINK'],
        'initial_state': 'SINK',
        'requirements': {'REQ.C': {'source': 'test', 'interpretation': 'sink'}},
        'variables': {'last': {'type': 'int', 'initial': 0}},
        'events': {'c.take': {'origin': 'network', 'fields': {'val': 'int'}}},
        'messages': {'done': {'fields': {'val': 'int'}}},
        'timers': {},
        'transitions': [
            {
                'id': 'C.TAKE',
                'from': 'SINK',
                'to': 'SINK',
                'event': 'c.take',
                'guard': True,
                'actions': [B.act_emit('done', val=B.ev('val'))],
                'requirements': ['REQ.C'],
            },
        ],
        'invariants': [{'id': 'C.OK', 'assert': True, 'requirements': ['REQ.C']}],
    }
    _save_json(mod_a, root / 'mod_a.json')
    _save_json(mod_b, root / 'mod_b.json')
    _save_json(mod_c, root / 'mod_c.json')
    recipe = {
        'schema': 'fsa-system-v1',
        'system_name': 'syn_sys',
        'bus_queue_cap': 8,
        'bus_byte_cap': 64,
        'bus_pool_bytes': 1024,
        'modules': {
            'mod_a': {'model': 'mod_a.json', 'prefix': 'fsa_ma', 'capacity': 1, 'byte_cap': 64, 'arena_cap': 1024},
            'mod_b': {'model': 'mod_b.json', 'prefix': 'fsa_mb', 'capacity': 2, 'free_state': 'IDLE', 'byte_cap': 64, 'arena_cap': 1024},
            'mod_c': {'model': 'mod_c.json', 'prefix': 'fsa_mc', 'capacity': 1, 'byte_cap': 64, 'arena_cap': 1024},
        },
        'host_outputs': ['OUT_A', 'OUT_DONE'],
        'routes': {
            'mod_a.to_out': {'kind': 'host_out', 'out_id': 'OUT_A'},
            'mod_a.to_b': {
                'kind': 'lookup_chain',
                'attempts': [
                    {
                        'kind': 'match',
                        'when_field_eq': [{'field': 'x', 'int': 1}],
                        'target': 'mod_b',
                        'in_states': ['IDLE'],
                        'match_vars': [],
                        'event': 'b.in',
                        'args': [{'from_field': 'y'}, {'from_field': 'x'}],
                    },
                ],
                'on_miss': {'kind': 'singleton', 'target': 'mod_c', 'event': 'c.take', 'args': [{'from_field': 'x'}]},
            },
            'mod_b.to_c': {'kind': 'singleton', 'target': 'mod_c', 'event': 'c.take', 'args': [{'from_field': 'val'}]},
            'mod_c.done': {'kind': 'host_out', 'out_id': 'OUT_DONE'},
        },
    }
    recipe_path = root / 'syn_sys.json'
    _save_json(recipe, recipe_path)
    out_gen = root / 'gen'
    system_codegen.generate_system(recipe_path, out_gen, fast_dispatch=True)
    return recipe_path, out_gen / 'syn_sys.c', out_gen


class TestTVM4System(unittest.TestCase):
    lean_bin: str | None = None
    clang_bin: str | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = os.environ.get('LEAN') or shutil.which('lean')
        cls.clang_bin = os.environ.get('CLANG') or shutil.which('clang')

    def _require_tools(self) -> None:
        if not self.lean_bin or not self.clang_bin:
            self.skipTest('lean and clang are required for M4 system TV tests')

    def _run(self, recipe: Path, c_src: Path, gen_dir: Path, out_dir: Path) -> dict:
        assert self.lean_bin and self.clang_bin
        return run_system_tv_check(
            recipe_path=recipe,
            c_source=c_src,
            include_dirs=[gen_dir],
            lean_bin=self.lean_bin,
            clang_bin=self.clang_bin,
            out_dir=out_dir,
        )

    def test_system_positive(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m4-pos-') as td:
            root = Path(td)
            recipe, c_src, gen_dir = _make_synthetic_system(root)
            rep = self._run(recipe, c_src, gen_dir, root / 'out')
            self.assertEqual(rep['status'], 'lean_proved')
            self.assertEqual(rep['routes_checked'], 4)
            self.assertIn('route_map_exact', rep['theorems_proved'])
            self.assertIn('direct_output_fastpath_sound', rep['theorems_proved'])
            self.assertIn('ring_fifo_checks_sound', rep['theorems_proved'])
            for axs in rep['axioms'].values():
                self.assertTrue(set(axs) <= {'propext', 'Classical.choice', 'Quot.sound'})

    def test_system_alpha_rename_passes(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m4-alpha-') as td:
            root = Path(td)
            recipe, c_src, gen_dir = _make_synthetic_system(root)
            src = c_src.read_text(encoding='utf-8')
            mut = re.sub(
                r'static\s+void\s+syn_sys_drain_bus\s*\([^)]*\)\s*\{.*?\n\}',
                lambda m: re.sub(r'\bit\b', 'it_alpha', m.group(0)),
                src,
                flags=re.DOTALL,
            )
            self.assertIn('it_alpha', mut)
            c_src.write_text(mut, encoding='utf-8')
            rep = self._run(recipe, c_src, gen_dir, root / 'out')
            self.assertEqual(rep['status'], 'lean_proved')

    def test_neg_delete_route_edge(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m4-del-') as td:
            root = Path(td)
            recipe, c_src, gen_dir = _make_synthetic_system(root)
            src = c_src.read_text(encoding='utf-8')
            mut = src.replace('FSA_MC_EV_C_TAKE', '0', 1)
            # Delete the singleton route table entry by zeroing its row in mod_msg_route
            mut = re.sub(r'(\{ 2U, 0U, 0U \})', '{ 0U, 0U, 0U }', src, count=1)
            if mut == src:
                mut = src.replace('{ 1U, (uint16_t)SYN_SYS_MOD_MOD_C', '{ 255U, (uint16_t)SYN_SYS_MOD_MOD_C', 1)
            self.assertNotEqual(mut, src)
            c_src.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVSystemCheckError, TVSystemFrontendError)):
                self._run(recipe, c_src, gen_dir, root / 'out')

    def test_neg_swap_dest_event(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m4-swap-') as td:
            root = Path(td)
            recipe, c_src, gen_dir = _make_synthetic_system(root)
            src = c_src.read_text(encoding='utf-8')
            mut = src.replace('SYN_SYS_OUT_OUT_DONE', 'SYN_SYS_OUT_OUT_A', 1)
            self.assertNotEqual(mut, src)
            c_src.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVSystemCheckError, TVSystemFrontendError)):
                self._run(recipe, c_src, gen_dir, root / 'out')

    def test_neg_mutate_rargs_projection(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m4-rargs-') as td:
            root = Path(td)
            recipe, c_src, gen_dir = _make_synthetic_system(root)
            src = c_src.read_text(encoding='utf-8')
            mut = src.replace(
                'fsa_val_t rargs[2] = { it->fields[1], it->fields[0] };',
                'fsa_val_t rargs[2] = { it->fields[0], it->fields[1] };',
                1,
            )
            self.assertNotEqual(mut, src)
            c_src.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVSystemCheckError, TVSystemFrontendError)):
                self._run(recipe, c_src, gen_dir, root / 'out')

    def test_neg_corrupt_fifo_wraparound(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m4-wrap-') as td:
            root = Path(td)
            recipe, c_src, gen_dir = _make_synthetic_system(root)
            src = c_src.read_text(encoding='utf-8')
            mut = src.replace(
                'sys->bus_tail = (uint16_t)((sys->bus_tail + 1U) % (uint16_t)SYN_SYS_BUS_QUEUE_CAP);',
                'sys->bus_tail = (uint16_t)(sys->bus_tail + 1U);',
                1,
            )
            self.assertNotEqual(mut, src)
            c_src.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVSystemCheckError, TVSystemFrontendError)):
                self._run(recipe, c_src, gen_dir, root / 'out')

    def test_neg_bypass_direct_output_guard(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m4-tdo-') as td:
            root = Path(td)
            recipe, c_src, gen_dir = _make_synthetic_system(root)
            src = c_src.read_text(encoding='utf-8')
            mut = src.replace(
                'if (sys->bus_count == 0U && syn_sys_try_direct_output(',
                'if (1 && syn_sys_try_direct_output(',
                1,
            )
            self.assertNotEqual(mut, src)
            c_src.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVSystemCheckError, TVSystemFrontendError)):
                self._run(recipe, c_src, gen_dir, root / 'out')


if __name__ == '__main__':
    unittest.main()
