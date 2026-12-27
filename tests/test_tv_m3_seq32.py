"""M3e/f tests for seq32 wraparound TV semantics and tv-runtime-cbmc harness CLI."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

from formal_spec_agent import codegen_lib, ir_builder as B
from formal_spec_agent.lean_timed_check import MODULES as BASE_LEAN_MODULES
from formal_spec_agent.tv_c_frontend import TVFrontendError
from formal_spec_agent.tv_check import (
    LEAN_DIR,
    TV_MODULES,
    TVCheckError,
    run_tv_check,
)
from formal_spec_agent.tv_runtime_cbmc import PRIMITIVES

STD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def _save_json(obj: dict, path: Path) -> None:
    path.write_text(json.dumps(obj, indent=2, sort_keys=False) + '\n', encoding='utf-8')


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _seq32_model() -> dict:
    """Self-contained synthetic protocol exercising seq32 wraparound ops."""
    return {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'synthetic-seq32',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['IDLE', 'OPEN'],
        'initial_state': 'IDLE',
        'requirements': {
            'REQ.SEQ': {
                'source': 'test',
                'interpretation': '32-bit modular sequence arithmetic and comparisons',
            },
        },
        'variables': {
            'base': {'type': 'seq32', 'initial': 0xFFFFFFF0},
            'nxt': {'type': 'seq32', 'initial': 0xFFFFFFF0},
            'span': {'type': 'int', 'initial': 0},
        },
        'events': {
            'e.open': {
                'origin': 'application',
                'fields': {'step': 'int'},
            },
            'e.ack': {
                'origin': 'application',
                'fields': {'ack': 'seq32'},
            },
        },
        'messages': {
            'out_seq': {'fields': {'base': 'seq32', 'nxt': 'seq32', 'span': 'int'}},
        },
        'timers': {},
        'transitions': [
            {
                'id': 'S.OPEN',
                'from': 'IDLE',
                'to': 'OPEN',
                'event': 'e.open',
                'guard': B.and_(
                    B.ge_(B.ev('step'), 1),
                    B.le_(B.ev('step'), 64),
                ),
                'actions': [
                    B.act_set('nxt', B.seq_add_(B.var('base'), B.ev('step'))),
                    B.act_set('span', B.seq_dist_(B.var('base'), B.var('nxt'))),
                    B.act_emit('out_seq', base=B.var('base'), nxt=B.var('nxt'), span=B.var('span')),
                ],
                'requirements': ['REQ.SEQ'],
            },
            {
                'id': 'S.ACK',
                'from': 'OPEN',
                'to': 'OPEN',
                'event': 'e.ack',
                'guard': B.and_(
                    B.seq_comp_(B.var('base'), B.ev('ack')),
                    B.seq_lt_(B.var('base'), B.ev('ack')),
                    B.seq_le_(B.ev('ack'), B.var('nxt')),
                    B.le_(B.seq_dist_(B.var('base'), B.ev('ack')), 64),
                ),
                'actions': [
                    B.act_set('span', B.seq_dist_(B.var('base'), B.ev('ack'))),
                    B.act_set('base', B.ev('ack')),
                ],
                'requirements': ['REQ.SEQ'],
            },
        ],
        'invariants': [
            {
                'id': 'S.SPAN',
                'assert': B.and_(B.ge_(B.var('span'), 0), B.le_(B.var('span'), 64)),
                'requirements': ['REQ.SEQ'],
            },
        ],
    }


class TestTVM3Seq32(unittest.TestCase):
    lean_bin: str | None = None
    clang_bin: str | None = None
    base_dir: tempfile.TemporaryDirectory[str] | None = None
    base_oleans: Path | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = os.environ.get('LEAN') or shutil.which('lean')
        cls.clang_bin = os.environ.get('CLANG') or shutil.which('clang')
        if not cls.lean_bin or not cls.clang_bin:
            return
        cls.base_dir = tempfile.TemporaryDirectory(prefix='fsa-tv-seq32-base-')
        cls.base_oleans = Path(cls.base_dir.name)
        for mod in (*BASE_LEAN_MODULES, *TV_MODULES):
            shutil.copy2(LEAN_DIR / f'{mod}.lean', cls.base_oleans / f'{mod}.lean')
        env = dict(os.environ, LEAN_PATH=str(cls.base_oleans))
        for mod in (*BASE_LEAN_MODULES, *TV_MODULES):
            proc = subprocess.run(
                [cls.lean_bin, '-o', f'{mod}.olean', f'{mod}.lean'],
                cwd=cls.base_oleans,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            if proc.returncode != 0:
                raise RuntimeError(f'Failed to precompile {mod}.lean:\n{proc.stdout}\n{proc.stderr}')

    @classmethod
    def tearDownClass(cls) -> None:
        if cls.base_dir is not None:
            cls.base_dir.cleanup()

    def _require_tools(self) -> None:
        if not self.lean_bin or not self.clang_bin:
            self.skipTest('lean and clang are required for seq32 translation validation tests')

    def _make_fixture(self, root: Path) -> tuple[Path, Path, Path]:
        model = _seq32_model()
        mp = root / 'syn_seq32.json'
        _save_json(model, mp)
        sd = root / 'src'
        sd.mkdir()
        h_text, c_text, _meta = codegen_lib.render(
            model,
            prefix='fsa_seqs',
            fast_dispatch=True,
            byte_cap=32,
        )
        rt_src = Path(codegen_lib.__file__).resolve().parent / 'codegen_lib_runtime.h'
        shutil.copy2(rt_src, sd / 'fsa_lib_runtime.h')
        (sd / 'fsa_seqs.h').write_text(h_text, encoding='utf-8')
        cp = sd / 'fsa_seqs.c'
        cp.write_text(c_text, encoding='utf-8')
        self.assertIn('fsa_seq_lt(', c_text)
        self.assertIn('fsa_seq_le(', c_text)
        self.assertIn('fsa_seq_add(', c_text)
        self.assertIn('fsa_seq_dist(', c_text)
        self.assertIn('fsa_seq_comparable(', c_text)
        return mp, cp, sd

    def _run(self, mp: Path, cp: Path, sd: Path, out: Path) -> dict:
        assert self.lean_bin and self.clang_bin and self.base_oleans
        return run_tv_check(
            model_path=mp,
            c_source=cp,
            include_dirs=[sd],
            config_mode='both',
            lean_bin=self.lean_bin,
            clang_bin=self.clang_bin,
            out_dir=out,
            base_oleans_dir=self.base_oleans,
            module_id='synthetic/seq32',
        )

    def test_seq32_wraparound_positive(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-seq32-pos-') as td:
            root = Path(td)
            mp, cp, sd = self._make_fixture(root)
            rep = self._run(mp, cp, sd, root / 'out')
            self.assertEqual(rep['status'], 'lean_proved')
            self.assertEqual(rep['rules_proved'], 2)
            self.assertEqual(rep['rules_total'], 2)
            self.assertEqual(rep['timers_total'], 0)
            self.assertGreater(len(rep['theorems_proved']), 0)
            self.assertEqual({k.removeprefix("TVProof.") for k in rep["axioms"]}, set(rep['theorems_proved']))
            for thm, axs in rep['axioms'].items():
                for ax in axs:
                    self.assertIn(ax, STD_AXIOMS, msg=f'{thm}: unexpected axiom {ax}')

    def test_neg_seq_lt_to_plain_int_lt(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-seq32-neg-') as td:
            root = Path(td)
            mp, cp, sd = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut, n = re.subn(
                r'fsa_seq_lt\(([^,]+),\s*([^)]+)\)',
                r'((\1) < (\2))',
                src,
                count=1,
            )
            self.assertEqual(n, 1)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVCheckError, TVFrontendError)):
                self._run(mp, cp, sd, root / 'out')

    def test_tv_runtime_cbmc_harnesses_syntax_and_honest_status(self) -> None:
        clang = shutil.which('clang') or shutil.which('cc')
        if not clang:
            self.skipTest('clang/cc required for tv-runtime-cbmc syntax check')
        rt_src = Path(codegen_lib.__file__).resolve().parent / 'codegen_lib_runtime.h'
        with tempfile.TemporaryDirectory(prefix='fsa-tv-cbmc-cli-') as td:
            out = Path(td) / 'cbmc_out'
            proc = subprocess.run(
                [
                    sys.executable, '-m', 'formal_spec_agent', 'tv-runtime-cbmc',
                    '--runtime-header', str(rt_src),
                    '--out', str(out),
                    '--clang', clang,
                    '--cbmc', '/nonexistent/cbmc-not-installed',
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=f'stdout={proc.stdout}\nstderr={proc.stderr}')
            summary = json.loads(proc.stdout.strip().splitlines()[-1])
            self.assertTrue(summary['syntax_ok'])
            self.assertEqual(summary['status'], 'not_run')
            self.assertEqual(summary['evidence_class'], 'contract_dependent')
            rep = json.loads((out / 'cbmc-report.json').read_text(encoding='utf-8'))
            results = rep['results']
            self.assertEqual(len(results), len(PRIMITIVES))
            self.assertEqual(len(results), 18)
            for item in results:
                self.assertEqual(item['syntax_check'], 'pass', msg=str(item))
                self.assertEqual(item['cbmc_status'], 'not_run')
                self.assertEqual(item['evidence_class'], 'contract_dependent')
                self.assertTrue((out / f'harness_{item["primitive"]}.c').is_file())

    def test_tv_runtime_cbmc_live_run(self) -> None:
        clang = shutil.which('clang') or shutil.which('cc')
        cbmc = shutil.which('cbmc')
        if not clang or not cbmc:
            self.skipTest('clang/cc and cbmc required for live tv-runtime-cbmc test')
        rt_src = Path(codegen_lib.__file__).resolve().parent / 'codegen_lib_runtime.h'
        with tempfile.TemporaryDirectory(prefix='fsa-tv-cbmc-live-') as td:
            out = Path(td) / 'cbmc_out'
            proc = subprocess.run(
                [
                    sys.executable, '-m', 'formal_spec_agent', 'tv-runtime-cbmc',
                    '--runtime-header', str(rt_src),
                    '--out', str(out),
                    '--clang', clang,
                    '--cbmc', cbmc,
                    '--run',
                    '--unwind', '34',
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=f'stdout={proc.stdout}\nstderr={proc.stderr}')
            summary = json.loads(proc.stdout.strip().splitlines()[-1])
            self.assertTrue(summary['syntax_ok'])
            self.assertTrue(summary['cbmc_available'])
            self.assertEqual(summary['primitives_total'], 18)
            self.assertEqual(summary['primitives_cbmc_proved'], 18)
            rep = json.loads((out / 'cbmc-report.json').read_text(encoding='utf-8'))
            self.assertTrue(rep['unwinding_assertions'])
            self.assertEqual(rep['primitives_contract_dependent'], 0)
            self.assertEqual(rep['primitives_external_tool_proved'], 9)
            self.assertEqual(rep['primitives_bounded'], 9)
            self.assertEqual(rep['evidence_class'], 'bounded')
            self.assertTrue(rep['cbmc_version'])
            for item in rep['results']:
                self.assertEqual(item['cbmc_status'], 'pass', msg=str(item))
                self.assertIn(item['evidence_class'], ('external_tool_proved', 'bounded'))


if __name__ == '__main__':
    unittest.main()
