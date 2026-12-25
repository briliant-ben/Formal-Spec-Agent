"""M3c tests for timed extended EFSM, timer scheduling/cancel, and certified arithmetic."""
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


def _timed_cert_model() -> dict:
    """Self-contained synthetic 2-timer protocol model (no TCP/IP/ARP dependency)."""
    return {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'synthetic-timers',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['IDLE', 'WAIT'],
        'initial_state': 'IDLE',
        'requirements': {
            'REQ.T': {
                'source': 'test',
                'interpretation': 'two timers with deterministic tie-break and bounded retry counter',
            },
        },
        'variables': {
            'tag': {'type': 'bytes', 'initial': []},
            'retries': {'type': 'int', 'initial': 0},
        },
        'events': {
            't.start': {'origin': 'application', 'fields': {'tag': 'bytes'}},
            't.ping': {'origin': 'application', 'fields': {}},
            't.stop': {'origin': 'application', 'fields': {}},
            't.life': {'origin': 'timer', 'fields': {}},
            't.retry': {'origin': 'timer', 'fields': {}},
        },
        'messages': {
            'tx_req': {'fields': {'tag': 'bytes', 'attempt': 'int'}},
        },
        'timers': {
            'life_tmr': {'event': 't.life'},
            'retry_tmr': {'event': 't.retry'},
        },
        'transitions': [
            {
                'id': 'T.START',
                'from': 'IDLE',
                'to': 'WAIT',
                'event': 't.start',
                'guard': B.le_(B.b_len(B.ev('tag')), 4),
                'actions': [
                    B.act_set('tag', B.b_slice(B.ev('tag'), 0, 4)),
                    B.act_set('retries', 0),
                    B.act_arm('life_tmr', 1000),
                    B.act_emit('tx_req', tag=B.b_slice(B.ev('tag'), 0, 4), attempt=0),
                ],
                'requirements': ['REQ.T'],
            },
            {
                'id': 'T.PING',
                'from': 'WAIT',
                'to': 'WAIT',
                'event': 't.ping',
                'guard': True,
                'actions': [
                    B.act_arm('retry_tmr', 250),
                ],
                'requirements': ['REQ.T'],
            },
            {
                'id': 'T.RETRY_AGAIN',
                'from': 'WAIT',
                'to': 'WAIT',
                'event': 't.retry',
                'guard': B.lt_(B.var('retries'), 3),
                'actions': [
                    B.act_set('retries', B.add_(B.var('retries'), 1)),
                    B.act_arm('retry_tmr', 250),
                    B.act_emit('tx_req', tag=B.b_slice(B.var('tag'), 0, 4), attempt=B.var('retries')),
                ],
                'requirements': ['REQ.T'],
            },
            {
                'id': 'T.RETRY_DONE',
                'from': 'WAIT',
                'to': 'IDLE',
                'event': 't.retry',
                'guard': B.ge_(B.var('retries'), 3),
                'actions': [
                    B.act_cancel('life_tmr'),
                    B.act_set('tag', B.bytes_lit([])),
                    B.act_set('retries', 0),
                ],
                'requirements': ['REQ.T'],
            },
            {
                'id': 'T.LIFE_EXPIRE',
                'from': 'WAIT',
                'to': 'IDLE',
                'event': 't.life',
                'guard': True,
                'actions': [
                    B.act_cancel('retry_tmr'),
                    B.act_set('tag', B.bytes_lit([])),
                    B.act_set('retries', 0),
                ],
                'requirements': ['REQ.T'],
            },
            {
                'id': 'T.STOP',
                'from': 'WAIT',
                'to': 'IDLE',
                'event': 't.stop',
                'guard': True,
                'actions': [
                    B.act_cancel('retry_tmr'),
                    B.act_cancel('life_tmr'),
                    B.act_set('tag', B.bytes_lit([])),
                    B.act_set('retries', 0),
                ],
                'requirements': ['REQ.T'],
            },
        ],
        'invariants': [
            {'id': 'T.TAG_LEN', 'assert': B.le_(B.b_len(B.var('tag')), 4), 'requirements': ['REQ.T']},
            {
                'id': 'T.RETRIES',
                'assert': B.and_(B.ge_(B.var('retries'), 0), B.le_(B.var('retries'), 3)),
                'requirements': ['REQ.T'],
            },
        ],
    }


class TestTVM3Timers(unittest.TestCase):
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
        cls.base_dir = tempfile.TemporaryDirectory(prefix='fsa-tv-m3c-base-')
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
            self.skipTest('lean and clang are required for M3c translation validation tests')

    def _make_fixture(self, root: Path) -> tuple[Path, Path, Path, Path, Path]:
        model = _timed_cert_model()
        model_path = root / 'syn_timers.json'
        _save_json(model, model_path)
        src_dir = root / 'src'
        src_dir.mkdir()
        h_text, c_text, _meta = codegen_lib.render(
            model,
            prefix='fsa_synt',
            fast_dispatch=True,
            byte_cap=64,
            byte_var_caps={'tag': 4},
            cert_var_bounds={'retries': (0, 3)},
            cert_invariants={'retries': ['T.RETRIES']},
        )
        rt_src = Path(codegen_lib.__file__).resolve().parent / 'codegen_lib_runtime.h'
        shutil.copy2(rt_src, src_dir / 'fsa_lib_runtime.h')
        hp = src_dir / 'fsa_synt.h'
        cp = src_dir / 'fsa_synt.c'
        hp.write_text(h_text, encoding='utf-8')
        cp.write_text(c_text, encoding='utf-8')
        self.assertIn('fsa_rt_add_cert(', c_text)
        cert_path = root / 'bounds-cert.json'
        _save_json({
            'schema': 'fsa-lean-bounds-cert-v1',
            'modules': {
                'syn_timers': {
                    'model': 'syn_timers.json',
                    'model_sha256': _sha256_file(model_path),
                    'int_bounds': {
                        'retries': {
                            'lo': 0,
                            'hi': 3,
                            'elision_safe': True,
                            'invariants': ['T.RETRIES'],
                        },
                    },
                    'byte_len_bounds': {
                        'tag': {'min': None, 'max': 4, 'param_max': [], 'invariants': ['T.TAG_LEN']},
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
            module_id='synthetic/timers',
        )

    def test_timers_positive_both_modes(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3c-pos-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            rep = self._run(mp, cp, sd, cert, root / 'out')
            self.assertEqual(rep['status'], 'lean_proved')
            self.assertEqual(rep['rules_proved'], 6)
            self.assertEqual(rep['rules_total'], 6)
            self.assertEqual(rep['timers_total'], 2)
            self.assertEqual(len(rep['cert_sites']), 1)
            self.assertTrue(rep['commit_before_emit_verified'])
            for thm in (
                'cert_site_0_safe',
                'pick_next_timer_refines_fast',
                'pick_next_timer_refines_strict',
                'commit_before_emit_fast',
                'commit_before_emit_strict',
                'advance_one_refines_fast',
                'advance_one_refines_strict',
                'advance_refines_fast',
                'advance_refines_strict',
                'step_ws_tick_refines_fast',
                'step_ws_tick_refines_strict',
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
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3c-alpha-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')

            def _rename_param(m: re.Match[str]) -> str:
                return re.sub(r'(?<!->)(?<!\.)\brt\b', 'rt_alpha', m.group(0))

            mut = re.sub(
                r'static\s+int\s+fsa_synt_(?:eval_guard|run_action)\s*\([^)]*\)\s*\{.*?\n\}',
                _rename_param,
                src,
                flags=re.DOTALL,
            )
            self.assertIn('rt_alpha', mut)
            cp.write_text(mut, encoding='utf-8')
            rep = self._run(mp, cp, sd, cert, root / 'out')
            self.assertEqual(rep['status'], 'lean_proved')

    def test_neg_due_gt_to_ge(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3c-due-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut = src.replace(
                'if (next < 0 || m->due[next] > at_ms)',
                'if (next < 0 || m->due[next] >= at_ms)',
                1,
            )
            self.assertNotEqual(mut, src)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVCheckError, TVFrontendError)):
                self._run(mp, cp, sd, cert, root / 'out')

    def test_neg_tiebreak_lt_to_gt(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3c-tie-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut = src.replace(
                'strcmp(fsa_synt_timer_names[i], fsa_synt_timer_names[next]) < 0',
                'strcmp(fsa_synt_timer_names[i], fsa_synt_timer_names[next]) > 0',
                1,
            )
            self.assertNotEqual(mut, src)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVCheckError, TVFrontendError)):
                self._run(mp, cp, sd, cert, root / 'out')

    def test_neg_drop_expiring_cancel(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3c-cancel-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut = src.replace(
                'if (expiring >= 0) m->active[expiring] = 0U;',
                '/* dropped expiring cancel */',
                1,
            )
            self.assertNotEqual(mut, src)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVCheckError, TVFrontendError)):
                self._run(mp, cp, sd, cert, root / 'out')

    def test_neg_add_cert_to_sub_cert(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3c-cert-') as td:
            root = Path(td)
            mp, cp, _hp, sd, cert = self._make_fixture(root)
            src = cp.read_text(encoding='utf-8')
            mut = src.replace(
                'fsa_rt_add_cert(rt, m->v[0], INT64_C(1))',
                'fsa_rt_sub_cert(rt, m->v[0], INT64_C(1))',
                1,
            )
            self.assertNotEqual(mut, src)
            cp.write_text(mut, encoding='utf-8')
            with self.assertRaises((TVCheckError, TVFrontendError)):
                self._run(mp, cp, sd, cert, root / 'out')


if __name__ == '__main__':
    unittest.main()
