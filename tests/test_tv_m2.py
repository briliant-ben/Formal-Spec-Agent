"""M2 tests for certified optimization (`*_cert`) IR-to-C99 Translation Validation.

Covers:
- Multi-state certified positive (`system-fast` + `system-strict` + `bounds_cert_claim_*` + `cert_site_*_safe` + `strict_fast_obs_equiv`)
- Missing `--bounds-cert` rejection when C calls `fsa_rt_*_cert`
- Stale/mismatched `bounds-cert.json` rejection (`model_sha256`, `formal_framework_commit`, `proof_manifest_sha256`)
- Forged tighter `[lo, hi]` range rejected semantically by Lean `bounds_cert_claim_*`
- Swapped `fsa_rt_add_cert` / `fsa_rt_sub_cert`, corrupted `rule_to_state`, and corrupted `se_bkt` rejected semantically in Lean
- Standalone real-overflowing model (valid `[0, INT64_MAX]` cert, removed guard) rejected semantically by Lean `cert_site_0_safe`
"""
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


INT64_MAX = 9223372036854775807
FAKE_COMMIT = 'a' * 40
FAKE_PROOF_SHA = 'b' * 64


def _save_json(obj: dict, path: Path) -> None:
    path.write_text(json.dumps(obj, indent=2, sort_keys=False) + '\n', encoding='utf-8')


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _multistate_model() -> dict:
    return {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'synthetic-res-port',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['UNINIT', 'READY', 'STOPPED'],
        'initial_state': 'UNINIT',
        'requirements': {'REQ.RES': {'source': 'test', 'interpretation': 'bounded resources'}},
        'variables': {
            'r0': {'type': 'int', 'initial': 0},
            'r1': {'type': 'int', 'initial': 0},
            'r2': {'type': 'int', 'initial': 0},
        },
        'events': {
            'res.start': {'origin': 'application', 'fields': {}},
            'res.stop': {'origin': 'application', 'fields': {}},
            'res.r0_inc': {'origin': 'application', 'fields': {}},
            'res.r0_dec': {'origin': 'application', 'fields': {}},
            'res.r1_inc': {'origin': 'application', 'fields': {}},
            'res.r1_dec': {'origin': 'application', 'fields': {}},
            'res.r2_inc': {'origin': 'application', 'fields': {}},
            'res.r2_dec': {'origin': 'application', 'fields': {}},
        },
        'messages': {},
        'timers': {},
        'transitions': [
            {'id': 'RES.START', 'from': 'UNINIT', 'to': 'READY', 'event': 'res.start', 'guard': True, 'actions': [], 'requirements': ['REQ.RES']},
            {'id': 'RES.RESTART', 'from': 'STOPPED', 'to': 'READY', 'event': 'res.start', 'guard': True, 'actions': [], 'requirements': ['REQ.RES']},
            {'id': 'RES.STOP', 'from': 'READY', 'to': 'STOPPED', 'event': 'res.stop', 'guard': True, 'actions': [], 'requirements': ['REQ.RES']},
            {'id': 'RES.R0_INC', 'from': 'READY', 'to': 'READY', 'event': 'res.r0_inc', 'guard': B.not_(B.ge_(B.var('r0'), 8)), 'actions': [B.act_set('r0', B.add_(B.var('r0'), 1))], 'requirements': ['REQ.RES']},
            {'id': 'RES.R0_DEC', 'from': 'READY', 'to': 'READY', 'event': 'res.r0_dec', 'guard': B.not_(B.le_(B.var('r0'), 0)), 'actions': [B.act_set('r0', B.sub_(B.var('r0'), 1))], 'requirements': ['REQ.RES']},
            {'id': 'RES.R1_INC', 'from': 'READY', 'to': 'READY', 'event': 'res.r1_inc', 'guard': B.not_(B.ge_(B.var('r1'), 8)), 'actions': [B.act_set('r1', B.add_(B.var('r1'), 1))], 'requirements': ['REQ.RES']},
            {'id': 'RES.R1_DEC', 'from': 'READY', 'to': 'READY', 'event': 'res.r1_dec', 'guard': B.not_(B.le_(B.var('r1'), 0)), 'actions': [B.act_set('r1', B.sub_(B.var('r1'), 1))], 'requirements': ['REQ.RES']},
            {'id': 'RES.R2_INC', 'from': 'READY', 'to': 'READY', 'event': 'res.r2_inc', 'guard': B.not_(B.ge_(B.var('r2'), 4)), 'actions': [B.act_set('r2', B.add_(B.var('r2'), 1))], 'requirements': ['REQ.RES']},
            {'id': 'RES.R2_DEC', 'from': 'READY', 'to': 'READY', 'event': 'res.r2_dec', 'guard': B.not_(B.le_(B.var('r2'), 0)), 'actions': [B.act_set('r2', B.sub_(B.var('r2'), 1))], 'requirements': ['REQ.RES']},
        ],
        'invariants': [
            {'id': 'RES.R0_BOUNDS', 'assert': B.and_(B.ge_(B.var('r0'), 0), B.le_(B.var('r0'), 8)), 'requirements': ['REQ.RES']},
            {'id': 'RES.R1_BOUNDS', 'assert': B.and_(B.ge_(B.var('r1'), 0), B.le_(B.var('r1'), 8)), 'requirements': ['REQ.RES']},
            {'id': 'RES.R2_BOUNDS', 'assert': B.and_(B.ge_(B.var('r2'), 0), B.le_(B.var('r2'), 4)), 'requirements': ['REQ.RES']},
        ],
    }


def _overflow_model() -> dict:
    return {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'synthetic-overflow',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['RUN'],
        'initial_state': 'RUN',
        'requirements': {'REQ.OVF': {'source': 'test', 'interpretation': 'overflow negative test'}},
        'variables': {
            'x': {'type': 'int', 'initial': 0},
        },
        'events': {
            'ovf.inc': {'origin': 'application', 'fields': {}},
        },
        'messages': {},
        'timers': {},
        'transitions': [
            {
                'id': 'OVF.INC',
                'from': 'RUN',
                'to': 'RUN',
                'event': 'ovf.inc',
                'guard': True,
                'actions': [B.act_set('x', B.add_(B.var('x'), 1))],
                'requirements': ['REQ.OVF'],
            }
        ],
        'invariants': [
            {'id': 'OVF.BOUNDS', 'assert': B.and_(B.ge_(B.var('x'), 0), B.le_(B.var('x'), INT64_MAX)), 'requirements': ['REQ.OVF']},
        ],
    }


def _write_cert_files(
    root: Path,
    model_id: str,
    model_sha: str,
    bounds: dict[str, tuple[int, int, list[str]]],
    *,
    commit: str = FAKE_COMMIT,
    proof_sha: str = FAKE_PROOF_SHA,
    fw_commit: str = FAKE_COMMIT,
    fw_proof_sha: str = FAKE_PROOF_SHA,
) -> tuple[Path, Path]:
    cert = {
        'schema': 'fsa-lean-bounds-cert-v1',
        'formal_framework_commit': commit,
        'modules': {
            model_id: {
                'model_sha256': model_sha,
                'proof_manifest_sha256': proof_sha,
                'int_bounds': {
                    v: {'elision_safe': True, 'lo': lo, 'hi': hi, 'invariants': invs}
                    for v, (lo, hi, invs) in bounds.items()
                },
            }
        },
    }
    fw = {
        'schema': 'tcpip-stack-formal-framework-v1',
        'commit': fw_commit,
        'modules': [
            {
                'id': f'arch/{model_id}',
                'proof_manifest_sha256': fw_proof_sha,
            }
        ],
    }
    cert_p = root / 'bounds-cert.json'
    fw_p = root / 'framework.json'
    _save_json(cert, cert_p)
    _save_json(fw, fw_p)
    return cert_p, fw_p


def _certify_action_ops(src: str) -> str:
    """Replace checked `fsa_rt_{add,sub}(` inside run_action with `fsa_rt_{add,sub}_cert(`."""
    def _rep(m: re.Match[str]) -> str:
        body = m.group(0)
        body = body.replace('fsa_rt_add(', 'fsa_rt_add_cert(')
        body = body.replace('fsa_rt_sub(', 'fsa_rt_sub_cert(')
        return body

    out = re.sub(
        r'static\s+int\s+\w+_run_action\s*\([^)]*\)\s*\{.*?\n\}',
        _rep,
        src,
        flags=re.DOTALL,
    )
    if 'fsa_rt_add_cert(' not in out:
        raise AssertionError('Did not inject fsa_rt_add_cert into run_action')
    return out


class TestTVM2(unittest.TestCase):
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
        cls.base_dir = tempfile.TemporaryDirectory(prefix='fsa-tv-m2-base-')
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
            self.skipTest('lean and clang are required for M2 translation validation tests')

    def _make_multistate_fixture(self, root: Path) -> tuple[Path, Path, Path, str]:
        model = _multistate_model()
        model_path = root / 'res_port.json'
        _save_json(model, model_path)
        src_dir = root / 'src'
        codegen_lib.generate_lib(model_path, src_dir, prefix='fsa_res', fast_dispatch=True)
        c_path = src_dir / 'fsa_res.c'
        c_path.write_text(_certify_action_ops(c_path.read_text(encoding='utf-8')), encoding='utf-8')
        return model_path, c_path, src_dir, _sha256_file(model_path)

    def test_multistate_certified_positive(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m2-pos-') as td:
            root = Path(td)
            model_path, c_path, src_dir, msha = self._make_multistate_fixture(root)
            cert_p, fw_p = _write_cert_files(
                root,
                'res_port',
                msha,
                {
                    'r0': (0, 8, ['RES.R0_BOUNDS']),
                    'r1': (0, 8, ['RES.R1_BOUNDS']),
                    'r2': (0, 4, ['RES.R2_BOUNDS']),
                },
            )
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
                module_id='synthetic/res_port',
            )
            self.assertEqual(rep['status'], 'lean_proved')
            self.assertEqual(len(rep['cert_sites']), 6)
            for i in range(6):
                self.assertIn(f'cert_site_{i}_safe', rep['theorems_proved'])
                self.assertIsNotNone(rep['cert_sites'][i]['line'])
            self.assertIn('strict_fast_obs_equiv', rep['theorems_proved'])
            self.assertEqual(rep['evidence_buckets']['lean_proved_cert_sites'], 6)

    def test_missing_and_stale_bounds_cert_rejected(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m2-stale-') as td:
            root = Path(td)
            model_path, c_path, src_dir, msha = self._make_multistate_fixture(root)
            bounds = {
                'r0': (0, 8, ['RES.R0_BOUNDS']),
                'r1': (0, 8, ['RES.R1_BOUNDS']),
                'r2': (0, 4, ['RES.R2_BOUNDS']),
            }
            # 1. Missing --bounds-cert
            with self.assertRaisesRegex(TVCheckError, 'no --bounds-cert'):
                run_tv_check(
                    model_path=model_path,
                    c_source=c_path,
                    include_dirs=[src_dir],
                    config_mode='both',
                    lean_bin=self.lean_bin,
                    clang_bin=self.clang_bin,
                    out_dir=root / 'out_missing',
                    base_oleans_dir=self.base_oleans,
                )
            # 2. Stale model_sha256
            cert_bad_m, fw_p = _write_cert_files(root, 'res_port', '0' * 64, bounds)
            with self.assertRaisesRegex(TVCheckError, 'model_sha256'):
                run_tv_check(
                    model_path=model_path,
                    c_source=c_path,
                    include_dirs=[src_dir],
                    config_mode='both',
                    bounds_cert_path=cert_bad_m,
                    formal_framework_path=fw_p,
                    lean_bin=self.lean_bin,
                    clang_bin=self.clang_bin,
                    out_dir=root / 'out_bad_model_sha',
                    base_oleans_dir=self.base_oleans,
                )
            # 3. Stale formal_framework_commit
            cert_bad_c, fw_c = _write_cert_files(root, 'res_port', msha, bounds, commit='c' * 40, fw_commit='d' * 40)
            with self.assertRaisesRegex(TVCheckError, 'commit'):
                run_tv_check(
                    model_path=model_path,
                    c_source=c_path,
                    include_dirs=[src_dir],
                    config_mode='both',
                    bounds_cert_path=cert_bad_c,
                    formal_framework_path=fw_c,
                    lean_bin=self.lean_bin,
                    clang_bin=self.clang_bin,
                    out_dir=root / 'out_bad_commit',
                    base_oleans_dir=self.base_oleans,
                )
            # 4. Stale proof_manifest_sha256
            cert_bad_p, fw_p2 = _write_cert_files(root, 'res_port', msha, bounds, proof_sha='e' * 64, fw_proof_sha='f' * 64)
            with self.assertRaisesRegex(TVCheckError, 'proof_manifest_sha256'):
                run_tv_check(
                    model_path=model_path,
                    c_source=c_path,
                    include_dirs=[src_dir],
                    config_mode='both',
                    bounds_cert_path=cert_bad_p,
                    formal_framework_path=fw_p2,
                    lean_bin=self.lean_bin,
                    clang_bin=self.clang_bin,
                    out_dir=root / 'out_bad_proof_sha',
                    base_oleans_dir=self.base_oleans,
                )

    def test_forged_tighter_range_and_semantic_mutations_rejected(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m2-neg-') as td:
            root = Path(td)
            model_path, c_path, src_dir, msha = self._make_multistate_fixture(root)
            # 1. Forged tighter range [0, 7] instead of [0, 8] -> fails Lean bounds_cert_claim_0_0
            cert_tight, fw_p = _write_cert_files(
                root,
                'res_port',
                msha,
                {
                    'r0': (0, 7, ['RES.R0_BOUNDS']),
                    'r1': (0, 8, ['RES.R1_BOUNDS']),
                    'r2': (0, 4, ['RES.R2_BOUNDS']),
                },
            )
            with self.assertRaisesRegex(TVCheckError, 'Lean check failed'):
                run_tv_check(
                    model_path=model_path,
                    c_source=c_path,
                    include_dirs=[src_dir],
                    config_mode='both',
                    bounds_cert_path=cert_tight,
                    formal_framework_path=fw_p,
                    lean_bin=self.lean_bin,
                    clang_bin=self.clang_bin,
                    out_dir=root / 'out_tight',
                    base_oleans_dir=self.base_oleans,
                )

            # Valid cert for C mutations (frozen IR/cert, refreshed C hash)
            cert_ok, fw_ok = _write_cert_files(
                root,
                'res_port',
                msha,
                {
                    'r0': (0, 8, ['RES.R0_BOUNDS']),
                    'r1': (0, 8, ['RES.R1_BOUNDS']),
                    'r2': (0, 4, ['RES.R2_BOUNDS']),
                },
            )
            orig = c_path.read_text(encoding='utf-8')
            mutations = {
                'swap_add_sub_cert': lambda s: s.replace('fsa_rt_add_cert(rt, m->v[0], INT64_C(1))', 'fsa_rt_sub_cert(rt, m->v[0], INT64_C(1))', 1),
                'corrupt_rule_to_state': lambda s: re.sub(
                    r'(rule_to_state\[\]\s*=\s*\{\s*)1U',
                    r'\g<1>2U',
                    s,
                    count=1,
                ),
                'corrupt_se_bkt': lambda s: re.sub(
                    r'(se_bkt\[[^\]]+\]\[[^\]]+\]\s*=\s*\{\s*\{\s*)0(\s*,\s*)-1',
                    r'\g<1>-1\g<2>0',
                    s,
                    count=1,
                ),
            }
            for name, fn in mutations.items():
                mutated = fn(orig)
                self.assertNotEqual(mutated, orig, f'Mutation {name} did not alter source')
                mut_dir = root / f'src_{name}'
                shutil.copytree(src_dir, mut_dir)
                mut_c = mut_dir / 'fsa_res.c'
                mut_c.write_text(mutated, encoding='utf-8')
                with self.assertRaisesRegex(TVCheckError, 'Lean check failed', msg=f'Mutation {name} should fail semantically'):
                    run_tv_check(
                        model_path=model_path,
                        c_source=mut_c,
                        include_dirs=[mut_dir],
                        config_mode='both',
                        bounds_cert_path=cert_ok,
                        formal_framework_path=fw_ok,
                        expected_c_sha256=_sha256_file(mut_c),
                        lean_bin=self.lean_bin,
                        clang_bin=self.clang_bin,
                        out_dir=root / f'out_{name}',
                        base_oleans_dir=self.base_oleans,
                    )

    def test_standalone_real_overflow_rejected_by_lean(self) -> None:
        """Valid bounds-cert `[0, INT64_MAX]`, removed guard -> `x + 1` can genuinely overflow!"""
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m2-ovf-') as td:
            root = Path(td)
            model = _overflow_model()
            model_path = root / 'ovf.json'
            _save_json(model, model_path)
            src_dir = root / 'src'
            codegen_lib.generate_lib(model_path, src_dir, prefix='fsa_ovf', fast_dispatch=True)
            c_path = src_dir / 'fsa_ovf.c'
            # Simulate an unsound generator eliding the check on `x + 1` despite `x` potentially equal to INT64_MAX.
            c_path.write_text(_certify_action_ops(c_path.read_text(encoding='utf-8')), encoding='utf-8')
            cert_p, fw_p = _write_cert_files(
                root,
                'ovf',
                _sha256_file(model_path),
                {'x': (0, INT64_MAX, ['OVF.BOUNDS'])},
            )
            with self.assertRaisesRegex(TVCheckError, 'Lean check failed'):
                run_tv_check(
                    model_path=model_path,
                    c_source=c_path,
                    include_dirs=[src_dir],
                    config_mode='both',
                    bounds_cert_path=cert_p,
                    formal_framework_path=fw_p,
                    expected_c_sha256=_sha256_file(c_path),
                    lean_bin=self.lean_bin,
                    clang_bin=self.clang_bin,
                    out_dir=root / 'out_ovf',
                    base_oleans_dir=self.base_oleans,
                )


if __name__ == '__main__':
    unittest.main()
