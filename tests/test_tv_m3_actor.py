"""M3a tests for multi-rule bucket dispatch, shared-action cert sites, and unbounded overflow counters."""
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
from formal_spec_agent.tv_check import (
    LEAN_DIR,
    TV_MODULES,
    TVCheckError,
    run_tv_check,
)


FAKE_COMMIT = 'a' * 40
FAKE_PROOF_SHA = 'b' * 64


def _save_json(obj: dict, path: Path) -> None:
    path.write_text(json.dumps(obj, indent=2, sort_keys=False) + '\n', encoding='utf-8')


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _actor_model() -> dict:
    """Synthetic multi-rule mutually-exclusive bucket + shared action cert + unbounded counter."""
    return {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'synthetic-actor',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['IDLE', 'RUNNING', 'STOPPED'],
        'initial_state': 'IDLE',
        'requirements': {'REQ.ACT': {'source': 'test', 'interpretation': 'bounded queue + monotonic counter'}},
        'variables': {
            'q_depth': {'type': 'int', 'initial': 0},
            'total': {'type': 'int', 'initial': 0},
        },
        'events': {
            'act.start': {'origin': 'application', 'fields': {}},
            'act.enq': {'origin': 'application', 'fields': {}},
            'act.disp': {'origin': 'application', 'fields': {}},
            'act.stop': {'origin': 'application', 'fields': {}},
        },
        'messages': {},
        'timers': {},
        'transitions': [
            {'id': 'ACT.START', 'from': 'IDLE', 'to': 'RUNNING', 'event': 'act.start', 'guard': True, 'actions': [], 'requirements': ['REQ.ACT']},
            {'id': 'ACT.RESTART', 'from': 'STOPPED', 'to': 'RUNNING', 'event': 'act.start', 'guard': True, 'actions': [], 'requirements': ['REQ.ACT']},
            {
                'id': 'ACT.ENQ_A',
                'from': 'RUNNING',
                'to': 'RUNNING',
                'event': 'act.enq',
                'guard': B.lt_(B.var('q_depth'), 2),
                'actions': [B.act_set('q_depth', B.add_(B.var('q_depth'), 1))],
                'requirements': ['REQ.ACT'],
            },
            {
                'id': 'ACT.ENQ_B',
                'from': 'RUNNING',
                'to': 'RUNNING',
                'event': 'act.enq',
                'guard': B.and_(B.ge_(B.var('q_depth'), 2), B.lt_(B.var('q_depth'), 4)),
                'actions': [B.act_set('q_depth', B.add_(B.var('q_depth'), 1))],
                'requirements': ['REQ.ACT'],
            },
            {
                'id': 'ACT.DISP',
                'from': 'RUNNING',
                'to': 'RUNNING',
                'event': 'act.disp',
                'guard': B.gt_(B.var('q_depth'), 0),
                'actions': [
                    B.act_set('q_depth', B.sub_(B.var('q_depth'), 1)),
                    B.act_set('total', B.add_(B.var('total'), 1)),
                ],
                'requirements': ['REQ.ACT'],
            },
            {'id': 'ACT.STOP', 'from': 'RUNNING', 'to': 'STOPPED', 'event': 'act.stop', 'guard': True, 'actions': [], 'requirements': ['REQ.ACT']},
        ],
        'invariants': [
            {'id': 'ACT.Q_BOUNDS', 'assert': B.and_(B.ge_(B.var('q_depth'), 0), B.le_(B.var('q_depth'), 4)), 'requirements': ['REQ.ACT']},
            {'id': 'ACT.TOT_NONNEG', 'assert': B.ge_(B.var('total'), 0), 'requirements': ['REQ.ACT']},
        ],
    }


def _write_cert_files(root: Path, model_id: str, model_sha: str) -> tuple[Path, Path]:
    cert = {
        'schema': 'fsa-lean-bounds-cert-v1',
        'formal_framework_commit': FAKE_COMMIT,
        'modules': {
            model_id: {
                'model_sha256': model_sha,
                'proof_manifest_sha256': FAKE_PROOF_SHA,
                'int_bounds': {
                    'q_depth': {'elision_safe': True, 'lo': 0, 'hi': 4, 'invariants': ['ACT.Q_BOUNDS']},
                },
            }
        },
    }
    fw = {
        'schema': 'tcpip-stack-formal-framework-v1',
        'commit': FAKE_COMMIT,
        'modules': [{'id': f'arch/{model_id}', 'proof_manifest_sha256': FAKE_PROOF_SHA}],
    }
    cert_p = root / 'bounds-cert.json'
    fw_p = root / 'framework.json'
    _save_json(cert, cert_p)
    _save_json(fw, fw_p)
    return cert_p, fw_p


def _certify_q_depth_ops(src: str) -> str:
    """Certify only `m->v[0]` (`q_depth`) ops inside run_action, leaving `m->v[1]` (`total`) checked."""
    def _rep(m: re.Match[str]) -> str:
        body = m.group(0)
        body = body.replace('fsa_rt_add(rt, m->v[0], INT64_C(1))', 'fsa_rt_add_cert(rt, m->v[0], INT64_C(1))')
        body = body.replace('fsa_rt_sub(rt, m->v[0], INT64_C(1))', 'fsa_rt_sub_cert(rt, m->v[0], INT64_C(1))')
        return body

    out = re.sub(
        r'static\s+int\s+\w+_run_action\s*\([^)]*\)\s*\{.*?\n\}',
        _rep,
        src,
        flags=re.DOTALL,
    )
    if 'fsa_rt_add_cert(' not in out or 'fsa_rt_sub_cert(' not in out:
        raise AssertionError('Did not inject q_depth cert ops into run_action')
    return out


class TestTVM3Actor(unittest.TestCase):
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
        cls.base_dir = tempfile.TemporaryDirectory(prefix='fsa-tv-m3a-base-')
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
            self.skipTest('lean and clang are required for M3a translation validation tests')

    def _make_actor_fixture(self, root: Path) -> tuple[Path, Path, Path, str]:
        model = _actor_model()
        model_path = root / 'actor.json'
        _save_json(model, model_path)
        src_dir = root / 'src'
        codegen_lib.generate_lib(model_path, src_dir, prefix='fsa_act', fast_dispatch=True)
        c_path = src_dir / 'fsa_act.c'
        c_path.write_text(_certify_q_depth_ops(c_path.read_text(encoding='utf-8')), encoding='utf-8')
        return model_path, c_path, src_dir, _sha256_file(model_path)

    def test_multirule_bucket_and_unbounded_counter_positive(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3a-pos-') as td:
            root = Path(td)
            model_path, c_path, src_dir, msha = self._make_actor_fixture(root)
            cert_p, fw_p = _write_cert_files(root, 'actor', msha)
            rep = run_tv_check(
                model_path=model_path,
                c_source=c_path,
                include_dirs=[src_dir],
                config_mode='both',
                bounds_cert_path=cert_p,
                formal_framework_path=fw_p,
                lean_bin=self.lean_bin,
                clang_bin=self.clang_bin,
                out_dir=root / 'out_pos',
                base_oleans_dir=self.base_oleans,
                module_id='synthetic/actor',
            )
            self.assertEqual(rep['status'], 'lean_proved')
            self.assertEqual(len(rep['cert_sites']), 2)
            self.assertIn('strict_fast_obs_equiv', rep['theorems_proved'])
            self.assertIn('resource_bounds', rep)
            self.assertTrue(rep['resource_bounds'])
            self.assertTrue(any(r['target_var'] == 'total' for r in rep['resource_bounds']))
            self.assertTrue(any('cert_site_0_' in t for t in rep['theorems_proved']))
            self.assertTrue(any('cert_site_1_' in t for t in rep['theorems_proved']))

    def test_overlapping_bucket_guard_and_swapped_cert_op_rejected(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m3a-neg-') as td:
            root = Path(td)
            model_path, c_path, src_dir, msha = self._make_actor_fixture(root)
            cert_p, fw_p = _write_cert_files(root, 'actor', msha)
            orig = c_path.read_text(encoding='utf-8')
            mutations = {
                'overlap_bucket_guard': lambda s: s.replace('INT64_C(2))) &&', 'INT64_C(1))) &&', 1)
                if 'INT64_C(2))) &&' in s
                else s.replace('m->v[0] >= INT64_C(2)', 'm->v[0] >= INT64_C(1)', 1),
                'swapped_cert_op': lambda s: s.replace(
                    'fsa_rt_add_cert(rt, m->v[0], INT64_C(1))',
                    'fsa_rt_sub_cert(rt, m->v[0], INT64_C(1))',
                    1,
                ),
            }
            for name, fn in mutations.items():
                mutated = fn(orig)
                self.assertNotEqual(mutated, orig, f'Mutation {name} did not alter source')
                mut_dir = root / f'src_{name}'
                shutil.copytree(src_dir, mut_dir)
                mut_c = mut_dir / 'fsa_act.c'
                mut_c.write_text(mutated, encoding='utf-8')
                with self.assertRaisesRegex(TVCheckError, 'Lean check failed', msg=f'Mutation {name} should fail semantically'):
                    run_tv_check(
                        model_path=model_path,
                        c_source=mut_c,
                        include_dirs=[mut_dir],
                        config_mode='both',
                        bounds_cert_path=cert_p,
                        formal_framework_path=fw_p,
                        expected_c_sha256=_sha256_file(mut_c),
                        lean_bin=self.lean_bin,
                        clang_bin=self.clang_bin,
                        out_dir=root / f'out_{name}',
                        base_oleans_dir=self.base_oleans,
                    )


if __name__ == '__main__':
    unittest.main()
