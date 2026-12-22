"""M3b tests for extended bytes, typed emits, commit-before-emit, and cross-mode equiv."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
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


def _save_json(obj: dict, path: Path) -> None:
    path.write_text(json.dumps(obj, indent=2, sort_keys=False) + '\n', encoding='utf-8')


def _bytes_emit_model() -> dict:
    """Self-contained synthetic byte/emit protocol model (no TCP/IP dependency)."""
    return {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'synthetic-bytes',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['IDLE', 'OPEN'],
        'initial_state': 'IDLE',
        'requirements': {'REQ.B': {'source': 'test', 'interpretation': 'bounded bytes and commit-before-emit'}},
        'variables': {
            'port': {'type': 'int', 'initial': 0},
            'addr': {'type': 'bytes', 'initial': []},
        },
        'events': {
            'b.open': {'origin': 'application', 'fields': {'addr': 'bytes', 'port': 'int'}},
            'b.send': {'origin': 'application', 'fields': {'port': 'int', 'payload': 'bytes'}},
            'b.close': {'origin': 'application', 'fields': {}},
        },
        'messages': {
            'tx_pkt': {'fields': {'dst': 'bytes', 'hdr': 'bytes', 'port': 'int'}},
        },
        'timers': {},
        'transitions': [
            {
                'id': 'B.OPEN',
                'from': 'IDLE',
                'to': 'OPEN',
                'event': 'b.open',
                'guard': B.and_(B.le_(B.b_len(B.ev('addr')), 8), B.and_(B.ge_(B.ev('port'), 1), B.le_(B.ev('port'), 65535))),
                'actions': [
                    B.act_set('addr', B.b_slice(B.ev('addr'), 0, 8)),
                    B.act_set('port', B.ev('port')),
                ],
                'requirements': ['REQ.B'],
            },
            {
                'id': 'B.SEND',
                'from': 'OPEN',
                'to': 'OPEN',
                'event': 'b.send',
                'guard': B.and_(B.ge_(B.ev('port'), 1), B.le_(B.ev('port'), 65535)),
                'actions': [
                    B.act_emit('tx_pkt', dst=B.var('addr'), hdr=B.b_concat(B.pack8(0), B.pack16be(B.ev('port'))), port=B.var('port')),
                ],
                'requirements': ['REQ.B'],
            },
            {
                'id': 'B.CLOSE',
                'from': 'OPEN',
                'to': 'IDLE',
                'event': 'b.close',
                'guard': True,
                'actions': [
                    B.act_set('addr', B.bytes_lit([])),
                    B.act_set('port', 0),
                ],
                'requirements': ['REQ.B'],
            },
        ],
        'invariants': [
            {'id': 'B.ADDR_LEN', 'assert': B.le_(B.b_len(B.var('addr')), 8), 'requirements': ['REQ.B']},
            {'id': 'B.PORT_BOUNDS', 'assert': B.and_(B.ge_(B.var('port'), 0), B.le_(B.var('port'), 65535)), 'requirements': ['REQ.B']},
        ],
    }


class TestTVM3Bytes(unittest.TestCase):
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
        cls.base_dir = tempfile.TemporaryDirectory(prefix='fsa-tv-m3b-base-')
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
            self.skipTest('lean and clang are required for M3b translation validation tests')

    def _make_fixture(self, root: Path) -> tuple[Path, Path, Path, Path]:
        model_path = root / 'syn_bytes.json'
        _save_json(_bytes_emit_model(), model_path)
        src_dir = root / 'src'
        codegen_lib.generate_lib(
            model_path,
            src_dir,
            prefix='fsa_synb',
            fast_dispatch=True,
            byte_cap=64,
            byte_var_caps={'addr': 8},
        )
        return model_path, src_dir / 'fsa_synb.c', src_dir / 'fsa_synb.h', src_dir

    def _run(self, model_path: Path, c_path: Path, src_dir: Path, out_dir: Path) -> dict:
        assert self.lean_bin and self.clang_bin
        return run_tv_check(
            model_path=model_path,
            c_source=c_path,
            include_dirs=[src_dir],
            config_mode='both',
            lean_bin=self.lean_bin,
            clang_bin=self.clang_bin,
            out_dir=out_dir,
            base_oleans_dir=self.base_oleans,
            module_id='synthetic/bytes',
        )

    def test_bytes_emit_positive_both_modes(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3b-pos-') as td:
            root = Path(td)
            mp, cp, _hp, sd = self._make_fixture(root)
            rep = self._run(mp, cp, sd, root / 'out')
            self.assertEqual(rep['status'], 'lean_proved')
            self.assertEqual(rep['rules_proved'], 3)
            self.assertEqual(rep['rules_total'], 3)
            self.assertTrue(rep['commit_before_emit_verified'])
            for thm in (
                'commit_before_emit_fast',
                'commit_before_emit_strict',
                'step_ws_refines_fast',
                'step_ws_refines_strict',
                'multi_step_trace_refines_fast',
                'multi_step_trace_refines_strict',
                'strict_fast_obs_equiv',
            ):
                self.assertIn(thm, rep['theorems_proved'])
            for ax_list in rep['axioms'].values():
                self.assertTrue(set(ax_list) <= {'propext', 'Classical.choice', 'Quot.sound'})

    def test_alpha_rename_rt_passes(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3b-alpha-') as td:
            root = Path(td)
            mp, cp, _hp, sd = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')

            def _rename_param(m: re.Match[str]) -> str:
                return re.sub(r'\brt\b', 'rt_alpha', m.group(0))

            mut = re.sub(
                r'static\s+int\s+fsa_synb_(?:eval_guard|run_action)\s*\([^)]*\)\s*\{.*?\n\}',
                _rename_param,
                src,
                flags=re.DOTALL,
            )
            self.assertIn('rt_alpha', mut)
            cp.write_text(mut, encoding='utf-8')
            rep = self._run(mp, cp, sd, root / 'out')
            self.assertEqual(rep['status'], 'lean_proved')

    def test_neg_slice_offset_off_by_one(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3b-slice-') as td:
            root = Path(td)
            mp, cp, _hp, sd = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut, n = re.subn(r'fsa_rt_slice\(([^,]+,\s*[^,]+,\s*)INT64_C\(0\)(\s*,\s*INT64_C\(8\))', r'fsa_rt_slice(\1INT64_C(1)\2', src, count=1)
            self.assertEqual(n, 1)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises(TVCheckError):
                self._run(mp, cp, sd, root / 'out')

    def test_neg_pack16_endian_swap(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3b-endian-') as td:
            root = Path(td)
            mp, cp, _hp, sd = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut, n = re.subn(
                r'(>>\s*)8(\)\s*&\s*UINT64_C\(0xFF\))',
                r'\g<1>0\2',
                src,
                count=1,
            )
            self.assertEqual(n, 1)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises(TVCheckError):
                self._run(mp, cp, sd, root / 'out')

    def test_neg_bvar_cap_off_by_one(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3b-cap-') as td:
            root = Path(td)
            mp, cp, hp, sd = self._make_fixture(root)
            hsrc = hp.read_text(encoding='utf-8')
            mut, n = re.subn(
                r'(#define\s+FSA_SYNB_BVAR_ADDR_CAP\s+)8(U?)',
                r'\g<1>7\2',
                hsrc,
                count=1,
            )
            self.assertEqual(n, 1)
            hp.write_text(mut, encoding='utf-8')
            with self.assertRaises(TVCheckError):
                self._run(mp, cp, sd, root / 'out')

    def test_neg_commit_before_emit_violation(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3b-cbe-') as td:
            root = Path(td)
            mp, cp, _hp, sd = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            # Move flush_emits before the error check inside run_action body only
            ra = re.search(r'(static\s+int\s+fsa_synb_run_action\s*\([^)]*\)\s*\{.*?\n\})', src, flags=re.DOTALL)
            self.assertIsNotNone(ra)
            body = ra.group(1)
            m = re.search(r'(if\s*\(\*rt->err\)\s*return\s*0;.*?)(fsa_synb_flush_emits\([^;]+;\s*)', body, flags=re.DOTALL)
            self.assertIsNotNone(m)
            mut_body = body[:m.start(1)] + m.group(2) + m.group(1) + body[m.end(2):]
            mut = src[:ra.start(1)] + mut_body + src[ra.end(1):]
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVCheckError, TVFrontendError)):
                self._run(mp, cp, sd, root / 'out')

    def test_neg_dropped_emit(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3b-drop-') as td:
            root = Path(td)
            mp, cp, _hp, sd = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut, n = re.subn(r'fsa_synb_push_msg_0\(ec,[^;]+;', '/* dropped emit */', src, count=1)
            self.assertEqual(n, 1)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVCheckError, TVFrontendError)):
                self._run(mp, cp, sd, root / 'out')


if __name__ == '__main__':
    unittest.main()
