"""M3d tests for extended IR-to-C99 TV ops: u32be, pack32, csum16, bitwise/mul, append_bvar, computed timers, cert sites, and guard overflow reporting."""
from __future__ import annotations

import hashlib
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


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _ext_ops_model() -> dict:
    """Self-contained synthetic protocol exercising M3d operations (no TCP/IP dependency)."""
    return {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'synthetic-ext-ops',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['IDLE', 'ACTIVE'],
        'initial_state': 'IDLE',
        'requirements': {
            'REQ.EXT': {
                'source': 'test',
                'interpretation': 'u32be/pack32/csum16/bitwise/append/computed-timer/cert/guard-ov',
            },
        },
        'variables': {
            'acc': {'type': 'bytes', 'initial': []},
            'word': {'type': 'int', 'initial': 0},
            'csum': {'type': 'int', 'initial': 0},
            'cnt': {'type': 'int', 'initial': 0},
        },
        'events': {
            'e.start': {
                'origin': 'application',
                'fields': {
                    'hdr': 'bytes',
                    'off': 'int',
                    'mult': 'int',
                },
            },
            'e.append': {
                'origin': 'application',
                'fields': {'chunk': 'bytes', 'flag': 'bool'},
            },
            'e.bump': {'origin': 'application', 'fields': {}},
            'e.tmr': {'origin': 'timer', 'fields': {}},
        },
        'messages': {
            'out_frame': {'fields': {'hdr': 'bytes', 'word': 'int', 'csum': 'int'}},
        },
        'timers': {
            'work_tmr': {'event': 'e.tmr'},
        },
        'transitions': [
            {
                'id': 'E.START',
                'from': 'IDLE',
                'to': 'ACTIVE',
                'event': 'e.start',
                'guard': B.and_(
                    B.ge_(B.b_len(B.ev('hdr')), 6),
                    B.le_(B.b_len(B.ev('hdr')), 16),
                    B.ge_(B.ev('off'), 0),
                    B.le_(B.add_(B.ev('off'), B.b_len(B.ev('hdr'))), 64),
                    B.ge_(B.ev('mult'), 1),
                    B.le_(B.ev('mult'), 4),
                    B.le_(B.u8(B.ev('hdr'), 4), 255),
                ),
                'actions': [
                    B.act_set('word', B.u32be_int(B.ev('hdr'), 0)),
                    B.act_set('csum', B.csum16(B.b_slice(B.ev('hdr'), 0, 16))),
                    B.act_set('acc', B.pack32be(B.u32be_int(B.ev('hdr'), 0))),
                    B.act_set('cnt', 1),
                    B.act_arm('work_tmr', B.add_(B.mul_(B.ev('mult'), 100), 25)),
                    B.act_emit(
                        'out_frame',
                        hdr=B.pack32be(B.u32be_int(B.ev('hdr'), 0)),
                        word=B.var('word'),
                        csum=B.var('csum'),
                    ),
                ],
                'requirements': ['REQ.EXT'],
            },
            {
                'id': 'E.APPEND',
                'from': 'ACTIVE',
                'to': 'ACTIVE',
                'event': 'e.append',
                'guard': B.and_(
                    B.ge_(B.b_len(B.ev('chunk')), 1),
                    B.le_(B.b_len(B.ev('chunk')), 8),
                    B.le_(B.add_(B.b_len(B.var('acc')), B.b_len(B.b_slice(B.ev('chunk'), 0, 8))), 32),
                ),
                'actions': [
                    B.act_set('acc', B.ite_(B.ev('flag'), B.b_slice(B.b_concat(B.var('acc'), B.b_slice(B.ev('chunk'), 0, 8)), 0, 32), B.var('acc'))),
                ],
                'requirements': ['REQ.EXT'],
            },
            {
                'id': 'E.BUMP',
                'from': 'ACTIVE',
                'to': 'ACTIVE',
                'event': 'e.bump',
                'guard': B.lt_(B.var('cnt'), 3),
                'actions': [
                    B.act_set('cnt', B.add_(B.var('cnt'), 1)),
                ],
                'requirements': ['REQ.EXT'],
            },
            {
                'id': 'E.TIMEOUT',
                'from': 'ACTIVE',
                'to': 'IDLE',
                'event': 'e.tmr',
                'guard': True,
                'actions': [
                    B.act_set('acc', B.bytes_lit([])),
                    B.act_set('word', 0),
                    B.act_set('csum', 0),
                    B.act_set('cnt', 0),
                ],
                'requirements': ['REQ.EXT'],
            },
        ],
        'invariants': [
            {'id': 'E.ACC_LEN', 'assert': B.le_(B.b_len(B.var('acc')), 32), 'requirements': ['REQ.EXT']},
            {'id': 'E.CNT', 'assert': B.and_(B.ge_(B.var('cnt'), 0), B.le_(B.var('cnt'), 3)), 'requirements': ['REQ.EXT']},
        ],
    }


class TestTVM3ExtOps(unittest.TestCase):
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
        cls.base_dir = tempfile.TemporaryDirectory(prefix='fsa-tv-m3d-base-')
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
            self.skipTest('lean and clang are required for M3d translation validation tests')

    def _make_fixture(self, root: Path) -> tuple[Path, Path, Path, Path, Path]:
        model = _ext_ops_model()
        model_path = root / 'syn_ext.json'
        _save_json(model, model_path)
        src_dir = root / 'src'
        src_dir.mkdir()
        h_text, c_text, _meta = codegen_lib.render(
            model,
            prefix='fsa_syne',
            fast_dispatch=True,
            byte_cap=64,
            byte_var_caps={'acc': 32},
            cert_var_bounds={'cnt': (0, 3)},
            cert_invariants={'cnt': ['E.CNT']},
        )
        rt_src = Path(codegen_lib.__file__).resolve().parent / 'codegen_lib_runtime.h'
        shutil.copy2(rt_src, src_dir / 'fsa_lib_runtime.h')
        hp = src_dir / 'fsa_syne.h'
        cp = src_dir / 'fsa_syne.c'
        hp.write_text(h_text, encoding='utf-8')
        cp.write_text(c_text, encoding='utf-8')
        self.assertIn('fsa_rt_add_cert(', c_text)
        cert_path = root / 'bounds-cert.json'
        _save_json({
            'schema': 'fsa-lean-bounds-cert-v1',
            'modules': {
                'syn_ext': {
                    'model': 'syn_ext.json',
                    'model_sha256': _sha256_file(model_path),
                    'int_bounds': {
                        'cnt': {
                            'lo': 0,
                            'hi': 3,
                            'elision_safe': True,
                            'invariants': ['E.CNT'],
                        },
                    },
                    'byte_len_bounds': {
                        'acc': {'min': None, 'max': 32, 'param_max': [], 'invariants': ['E.ACC_LEN']},
                    },
                },
            },
        }, cert_path)
        return model_path, cp, hp, src_dir, cert_path

    def _run(self, model_path: Path, c_path: Path, src_dir: Path, cert_path: Path, out_dir: Path) -> dict:
        assert self.lean_bin and self.clang_bin
        return run_tv_check(
            model_path=model_path,
            c_source=c_path,
            include_dirs=[src_dir],
            config_mode='both',
            lean_bin=self.lean_bin,
            clang_bin=self.clang_bin,
            out_dir=out_dir,
            bounds_cert_path=cert_path,
            base_oleans_dir=self.base_oleans,
            module_id='synthetic/ext_ops',
        )

    def test_ext_ops_positive_both_modes(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3d-pos-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            rep = self._run(mp, cp, sd, cert, root / 'out')
            self.assertEqual(rep['status'], 'lean_proved')
            self.assertEqual(rep['rules_proved'], 4)
            self.assertEqual(rep['rules_total'], 4)
            self.assertEqual(rep['timers_total'], 1)
            self.assertEqual(len(rep['cert_sites']), 1)
            self.assertTrue(rep['commit_before_emit_verified'])
            # Guard 0 contains an uncertified `rt_add` (`off + len(hdr) <= 64`)
            self.assertIn(0, rep['guard_overflow_possible'])
            # Rule 1 appends to `acc` via `if_append_bvar` / `append_bvar`
            self.assertTrue(rep['runtime_byte_cap_possible'])
            self.assertIn(1, rep['runtime_byte_cap_rules'])
            for ax_list in rep['axioms'].values():
                self.assertTrue(set(ax_list) <= {'propext', 'Classical.choice', 'Quot.sound'})

    def test_alpha_rename_rt_passes(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3d-alpha-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')

            def _rename_param(m: re.Match[str]) -> str:
                return re.sub(r'(?<!->)(?<!\.)\brt\b', 'rt_alpha', m.group(0))

            mut = re.sub(
                r'static\s+int\s+fsa_syne_(?:eval_guard|run_action)\s*\([^)]*\)\s*\{.*?\n\}',
                _rename_param,
                src,
                flags=re.DOTALL,
            )
            self.assertIn('rt_alpha', mut)
            cp.write_text(mut, encoding='utf-8')
            rep = self._run(mp, cp, sd, cert, root / 'out')
            self.assertEqual(rep['status'], 'lean_proved')

    def test_neg_u32be_offset_plus_one(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3d-u32-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut = src.replace('fsa_rt_u32be(rt,', 'fsa_rt_u32be(rt,', 1)
            mut = re.sub(
                r'(fsa_rt_u32be\([^,]+,\s*[^,]+,\s*)INT64_C\(0\)',
                r'\1INT64_C(1)',
                src,
                count=1,
            )
            self.assertNotEqual(mut, src)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVCheckError, TVFrontendError)):
                self._run(mp, cp, sd, cert, root / 'out')

    def test_neg_timer_mul_to_add(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3d-tmr-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut = src.replace('INT64_C(100))', 'INT64_C(101))', 1)
            self.assertNotEqual(mut, src)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVCheckError, TVFrontendError)):
                self._run(mp, cp, sd, cert, root / 'out')

    def test_neg_add_cert_to_sub_cert(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3d-cert-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut = src.replace(
                'fsa_rt_add_cert(rt, m->v[1], INT64_C(1))',
                'fsa_rt_sub_cert(rt, m->v[1], INT64_C(1))',
                1,
            )
            if mut == src:
                mut = re.sub(
                    r'fsa_rt_add_cert\(rt,\s*(m->v\[\d+\]),\s*INT64_C\(1\)\)',
                    r'fsa_rt_sub_cert(rt, \1, INT64_C(1))',
                    src,
                    count=1,
                )
            self.assertNotEqual(mut, src)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVCheckError, TVFrontendError)):
                self._run(mp, cp, sd, cert, root / 'out')


if __name__ == '__main__':
    unittest.main()
