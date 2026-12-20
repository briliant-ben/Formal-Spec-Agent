"""M1 tests for generic IR-to-C99 Translation Validation (`tv-check`).

Covers:
- Positive end-to-end validation (`system-fast` + `system-strict` + `strict_fast_obs_equiv`)
- Synthetic failure-rollback verification (Lean `TVCore.evalStepWs` + compiled C binary)
- Alpha-rename positive equivalence (local parameter renaming preserves proof)
- Integrity negative test (`--expected-c-sha256` mismatch rejected before Lean)
- Four semantic negative tests on isolated mutated C copies (frozen IR & theorem goals):
  1. Empty-pool guard mutated from `> 0` (`!(v <= 0)`) to `>= 0` (`!(v < 0)`)
  2. Swapped write slots (`v[0]` and `v[1]` swapped in alloc action)
  3. Corrupted `se_bkt` event bucket mapping
  4. Mutated reset constant (`128` -> `127`)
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

from formal_spec_agent import codegen_lib
from formal_spec_agent.lean_timed_check import MODULES as BASE_LEAN_MODULES
from formal_spec_agent.tv_c_frontend import parse_c_module
from formal_spec_agent.tv_check import (
    LEAN_DIR,
    TV_MODULES,
    TVCheckError,
    _render_c_module_def,
    run_tv_check,
)
from formal_spec_agent import ir_builder as B


def _save_json(model: dict, path: Path) -> None:
    path.write_text(json.dumps(model, indent=2, sort_keys=False) + '\n', encoding='utf-8')


INT64_MAX = 9223372036854775807


def _pool_model() -> dict:
    return {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'synthetic-pool',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['READY'],
        'initial_state': 'READY',
        'requirements': {'REQ.POOL': {'source': 'test', 'interpretation': 'pool conservation'}},
        'variables': {
            'free_slots': {'type': 'int', 'initial': 128},
            'used_slots': {'type': 'int', 'initial': 0},
        },
        'events': {
            'pool.alloc': {'origin': 'application', 'fields': {}},
            'pool.free': {'origin': 'application', 'fields': {}},
            'pool.reset': {'origin': 'application', 'fields': {}},
        },
        'messages': {},
        'timers': {},
        'transitions': [
            {
                'id': 'P.ALLOC',
                'from': 'READY',
                'to': 'READY',
                'event': 'pool.alloc',
                'guard': B.not_(B.le_(B.var('free_slots'), 0)),
                'actions': [
                    B.act_set('free_slots', B.sub_(B.var('free_slots'), 1)),
                    B.act_set('used_slots', B.add_(B.var('used_slots'), 1)),
                ],
                'requirements': ['REQ.POOL'],
            },
            {
                'id': 'P.FREE',
                'from': 'READY',
                'to': 'READY',
                'event': 'pool.free',
                'guard': B.not_(B.le_(B.var('used_slots'), 0)),
                'actions': [
                    B.act_set('free_slots', B.add_(B.var('free_slots'), 1)),
                    B.act_set('used_slots', B.sub_(B.var('used_slots'), 1)),
                ],
                'requirements': ['REQ.POOL'],
            },
            {
                'id': 'P.RESET',
                'from': 'READY',
                'to': 'READY',
                'event': 'pool.reset',
                'guard': True,
                'actions': [
                    B.act_set('free_slots', 128),
                    B.act_set('used_slots', 0),
                ],
                'requirements': ['REQ.POOL'],
            },
        ],
        'invariants': [
            {
                'id': 'P.SUM',
                'assert': B.eq_(B.add_(B.var('free_slots'), B.var('used_slots')), 128),
                'requirements': ['REQ.POOL'],
            },
            {
                'id': 'P.NONNEG',
                'assert': B.and_(B.ge_(B.var('free_slots'), 0), B.ge_(B.var('used_slots'), 0)),
                'requirements': ['REQ.POOL'],
            },
        ],
    }


def _rollback_model() -> dict:
    return {
        'ir_version': '0.6',
        'semantics': 'flat-efsm-atomic-ordered-v1',
        'protocol': 'synthetic-rollback',
        'scope': {'terminal_states': [], 'excluded': []},
        'states': ['RUN'],
        'initial_state': 'RUN',
        'requirements': {'REQ.RB': {'source': 'test', 'interpretation': 'atomic rollback'}},
        'variables': {
            'counter': {'type': 'int', 'initial': 10},
            'trigger': {'type': 'int', 'initial': 1},
        },
        'events': {
            'rb.boom': {'origin': 'application', 'fields': {}},
        },
        'messages': {},
        'timers': {},
        'transitions': [
            {
                'id': 'RB.BOOM',
                'from': 'RUN',
                'to': 'RUN',
                'event': 'rb.boom',
                'guard': True,
                'actions': [
                    B.act_set('counter', B.add_(B.var('counter'), 1)),
                    B.act_set('trigger', B.add_(B.var('trigger'), INT64_MAX)),
                ],
                'requirements': ['REQ.RB'],
            }
        ],
        'invariants': [],
    }


def _generate_c(model: dict, out_dir: Path, prefix: str) -> tuple[Path, Path]:
    tmp_model = out_dir.parent / f'{prefix}_model.json'
    _save_json(model, tmp_model)
    codegen_lib.generate_lib(tmp_model, out_dir, prefix=prefix, fast_dispatch=True)
    return out_dir / f'{prefix}.c', out_dir / f'{prefix}.h'


def _alpha_rename_c(src: str) -> str:
    """Rename local parameter/variable `rt` -> `rt_alpha` inside eval_guard/run_action."""
    def _ren(m: re.Match[str]) -> str:
        body = m.group(0)
        body = re.sub(r'\brt\b', 'rt_alpha', body)
        return body

    out = re.sub(
        r'static\s+int\s+\w+_(?:eval_guard|run_action)\s*\([^)]*\)\s*\{.*?\n\}',
        _ren,
        src,
        flags=re.DOTALL,
    )
    if out == src:
        raise AssertionError('Alpha-rename did not modify generated C source')
    return out


class TestTVM1(unittest.TestCase):
    lean_bin: str | None = None
    clang_bin: str | None = None
    cc_bin: str | None = None
    base_dir: tempfile.TemporaryDirectory[str] | None = None
    base_oleans: Path | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = os.environ.get('LEAN') or shutil.which('lean')
        cls.clang_bin = os.environ.get('CLANG') or shutil.which('clang')
        cls.cc_bin = shutil.which('gcc') or cls.clang_bin
        if not cls.lean_bin or not cls.clang_bin:
            return
        cls.base_dir = tempfile.TemporaryDirectory(prefix='fsa-tv-m1-base-')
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
            self.skipTest('lean and clang are required for M1 translation validation tests')

    def _write_pool_fixture(self, root: Path) -> tuple[Path, Path, Path]:
        model = _pool_model()
        model_path = root / 'pool.json'
        _save_json(model, model_path)
        src_dir = root / 'src'
        c_path, _ = _generate_c(model, src_dir, 'fsa_pool')
        return model_path, c_path, src_dir

    def test_positive_both_modes_and_alpha_rename(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m1-pos-') as td:
            root = Path(td)
            model_path, c_path, src_dir = self._write_pool_fixture(root)
            rep = run_tv_check(
                model_path=model_path,
                c_source=c_path,
                include_dirs=[src_dir],
                config_mode='both',
                lean_bin=self.lean_bin,
                clang_bin=self.clang_bin,
                out_dir=root / 'out_pos',
                base_oleans_dir=self.base_oleans,
                module_id='synthetic/pool',
            )
            self.assertEqual(rep['status'], 'lean_proved')
            self.assertIn('strict_fast_obs_equiv', rep['theorems_proved'])
            self.assertTrue((root / 'out_pos' / 'tv-summary.md').is_file())
            self.assertTrue((root / 'out_pos' / 'tv-report.json').is_file())

            # Alpha-rename local C parameters/vars -> proof must still pass
            alpha_dir = root / 'src_alpha'
            shutil.copytree(src_dir, alpha_dir)
            renamed_c = alpha_dir / 'fsa_pool.c'
            renamed_c.write_text(_alpha_rename_c(c_path.read_text(encoding='utf-8')), encoding='utf-8')
            rep2 = run_tv_check(
                model_path=model_path,
                c_source=renamed_c,
                include_dirs=[alpha_dir],
                config_mode='both',
                lean_bin=self.lean_bin,
                clang_bin=self.clang_bin,
                out_dir=root / 'out_alpha',
                base_oleans_dir=self.base_oleans,
                module_id='synthetic/pool_alpha',
            )
            self.assertEqual(rep2['status'], 'lean_proved')

    def test_integrity_hash_mismatch_rejected(self) -> None:
        self._require_tools()
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m1-hash-') as td:
            root = Path(td)
            model_path, c_path, src_dir = self._write_pool_fixture(root)
            with self.assertRaisesRegex(TVCheckError, 'SHA-256 mismatch'):
                run_tv_check(
                    model_path=model_path,
                    c_source=c_path,
                    include_dirs=[src_dir],
                    config_mode='both',
                    lean_bin=self.lean_bin,
                    clang_bin=self.clang_bin,
                    out_dir=root / 'out_bad_hash',
                    expected_c_sha256='0' * 64,
                    base_oleans_dir=self.base_oleans,
                )

    def test_four_semantic_mutations_rejected(self) -> None:
        self._require_tools()
        mutations = {
            'guard_gt_to_ge': lambda s: s.replace('!(m->v[0] <= INT64_C(0))', '!(m->v[0] < INT64_C(0))', 1),
            'swapped_slots': lambda s: s.replace(
                'm->v[0] = fsa_rt_sub(rt, m->v[0], INT64_C(1));\n            m->v[1] = fsa_rt_add(rt, m->v[1], INT64_C(1));',
                'm->v[1] = fsa_rt_sub(rt, m->v[1], INT64_C(1));\n            m->v[0] = fsa_rt_add(rt, m->v[0], INT64_C(1));',
                1,
            ),
            'corrupted_se_bkt': lambda s: re.sub(
                r'(se_bkt\[[^\]]+\]\[[^\]]+\]\s*=\s*\{\s*\{\s*)0(\s*,\s*)1',
                r'\g<1>1\g<2>0',
                s,
                count=1,
            ),
            'reset_const_127': lambda s: s.replace('m->v[0] = INT64_C(128);', 'm->v[0] = INT64_C(127);', 1),
        }
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m1-neg-') as td:
            root = Path(td)
            model_path, c_path, src_dir = self._write_pool_fixture(root)
            orig = c_path.read_text(encoding='utf-8')
            for name, fn in mutations.items():
                mutated = fn(orig)
                self.assertNotEqual(mutated, orig, f'Mutation {name} did not alter source')
                mut_dir = root / f'src_{name}'
                shutil.copytree(src_dir, mut_dir)
                mut_c = mut_dir / 'fsa_pool.c'
                mut_c.write_text(mutated, encoding='utf-8')
                sha = hashlib.sha256(mut_c.read_bytes()).hexdigest()
                with self.assertRaisesRegex(TVCheckError, 'Lean check failed', msg=f'Mutation {name} should fail semantically'):
                    run_tv_check(
                        model_path=model_path,
                        c_source=mut_c,
                        include_dirs=[mut_dir],
                        config_mode='both',
                        lean_bin=self.lean_bin,
                        clang_bin=self.clang_bin,
                        out_dir=root / f'out_{name}',
                        expected_c_sha256=sha,
                        base_oleans_dir=self.base_oleans,
                    )

    def test_synthetic_failure_rollback_lean_and_c(self) -> None:
        self._require_tools()
        if not self.cc_bin:
            self.skipTest('C compiler required for rollback execution check')
        with tempfile.TemporaryDirectory(prefix='fsa-tv-m1-rb-') as td:
            root = Path(td)
            model = _rollback_model()
            src_dir = root / 'src'
            c_path, h_path = _generate_c(model, src_dir, 'fsa_rb')

            # 1. Verify via Clang AST + Lean TVCore.evalStepWs
            parsed_rb1 = parse_c_module(
                c_path,
                include_dirs=[src_dir],
                defines=['FSA_RB_ATOMIC_ROLLBACK=1', 'FSA_RB_CHECK_CONFLICTS=0', 'FSA_RB_CHECK_INVARIANTS=0'],
                clang=self.clang_bin,
                require_scalar_subset=True,
            )
            parsed_rb0 = parse_c_module(
                c_path,
                include_dirs=[src_dir],
                defines=['FSA_RB_ATOMIC_ROLLBACK=0', 'FSA_RB_CHECK_CONFLICTS=0', 'FSA_RB_CHECK_INVARIANTS=0'],
                clang=self.clang_bin,
                require_scalar_subset=True,
            )
            lean_file = root / 'RollbackCheck.lean'
            lean_file.write_text(
                'import TVCore\n'
                'open FormalSpecAgent.TVRuntime FormalSpecAgent.TVCore\n'
                + _render_c_module_def('rb1', parsed_rb1)
                + '\n'
                + _render_c_module_def('rb0', parsed_rb0)
                + '\n'
                'theorem rb1_restores_counter :\n'
                '    ∃ c0, evalInit cfg_rb1 cModule_rb1 = some (FSA_OK, c0) ∧\n'
                '      ∃ c1, evalStepWs cfg_rb1 cModule_rb1 c0 0 0 0 = some (-FSA_ERR_OVERFLOW, c1, 0) ∧\n'
                '        c1.vars 0 = 10 := by\n'
                '  refine ⟨((evalInit cfg_rb1 cModule_rb1).map Prod.snd).getD zeroCMachine, ?_, ?_⟩\n'
                '  · simp [evalInit, cfg_rb1, cModule_rb1, evalAssigns, evalExpr, setCVar, zeroCMachine, FSA_OK]\n'
                '  · refine ⟨((evalStepWs cfg_rb1 cModule_rb1 (((evalInit cfg_rb1 cModule_rb1).map Prod.snd).getD zeroCMachine) 0 0 0).map (fun t => t.2.1)).getD zeroCMachine, ?_, ?_⟩\n'
                '    · simp [evalStepWs, evalAdvanceOne, fsaNormEventArgsZero, evalFire, evalBucketAux, evalGuard, evalRunAction, evalAssigns, evalExpr, setCVar, lookupBucketId, bucketSlice, cfg_rb1, cModule_rb1, zeroCMachine, fsaAdd, FSA_OK, FSA_ERR_OVERFLOW, FSA_ERR_INVALID_ARG, Int64Min, Int64Max, evalInit]\n'
                '    · simp [evalStepWs, evalAdvanceOne, fsaNormEventArgsZero, evalFire, evalBucketAux, evalGuard, evalRunAction, evalAssigns, evalExpr, setCVar, lookupBucketId, bucketSlice, cfg_rb1, cModule_rb1, zeroCMachine, fsaAdd, FSA_OK, FSA_ERR_OVERFLOW, FSA_ERR_INVALID_ARG, Int64Min, Int64Max, evalInit]\n'
                'theorem rb0_leaks_counter :\n'
                '    ∃ c0, evalInit cfg_rb0 cModule_rb0 = some (FSA_OK, c0) ∧\n'
                '      ∃ c1, evalStepWs cfg_rb0 cModule_rb0 c0 0 0 0 = some (-FSA_ERR_OVERFLOW, c1, 0) ∧\n'
                '        c1.vars 0 = 11 := by\n'
                '  refine ⟨((evalInit cfg_rb0 cModule_rb0).map Prod.snd).getD zeroCMachine, ?_, ?_⟩\n'
                '  · simp [evalInit, cfg_rb0, cModule_rb0, evalAssigns, evalExpr, setCVar, zeroCMachine, FSA_OK]\n'
                '  · refine ⟨((evalStepWs cfg_rb0 cModule_rb0 (((evalInit cfg_rb0 cModule_rb0).map Prod.snd).getD zeroCMachine) 0 0 0).map (fun t => t.2.1)).getD zeroCMachine, ?_, ?_⟩\n'
                '    · simp [evalStepWs, evalAdvanceOne, fsaNormEventArgsZero, evalFire, evalBucketAux, evalGuard, evalRunAction, evalAssigns, evalExpr, setCVar, lookupBucketId, bucketSlice, cfg_rb0, cModule_rb0, zeroCMachine, fsaAdd, FSA_OK, FSA_ERR_OVERFLOW, FSA_ERR_INVALID_ARG, Int64Min, Int64Max, evalInit]\n'
                '    · simp [evalStepWs, evalAdvanceOne, fsaNormEventArgsZero, evalFire, evalBucketAux, evalGuard, evalRunAction, evalAssigns, evalExpr, setCVar, lookupBucketId, bucketSlice, cfg_rb0, cModule_rb0, zeroCMachine, fsaAdd, FSA_OK, FSA_ERR_OVERFLOW, FSA_ERR_INVALID_ARG, Int64Min, Int64Max, evalInit]\n',
                encoding='utf-8',
            )
            env = dict(os.environ, LEAN_PATH=str(self.base_oleans))
            lproc = subprocess.run(
                [self.lean_bin, str(lean_file)],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            self.assertEqual(lproc.returncode, 0, f'Lean rollback check failed:\n{lproc.stdout}\n{lproc.stderr}')

            # 2. Verify native compiled C behavior for both ATOMIC_ROLLBACK=1 and 0
            driver = root / 'driver.c'
            driver.write_text(
                '#include <stdio.h>\n'
                f'#include "{h_path.name}"\n'
                'int main(void) {\n'
                '  fsa_rb_machine_t m, saved;\n'
                '  uint8_t scratch[FSA_RB_STEP_SCRATCH_BYTES];\n'
                '  fsa_arena_t arena = fsa_arena_make(scratch, sizeof(scratch));\n'
                '  int last_rule = -1;\n'
                '  if (fsa_rb_init(&m) != FSA_OK) return 10;\n'
                '  int rc = fsa_rb_step_ws(&m, 0, 0, NULL, 0, NULL, NULL, &arena, &saved, &last_rule);\n'
                '  printf("%d %lld\\n", rc, (long long)m.v[0]);\n'
                '  return 0;\n'
                '}\n',
                encoding='utf-8',
            )
            for rb_flag, expected_v0 in ((1, '10'), (0, '11')):
                exe = root / f'rb_{rb_flag}'
                bproc = subprocess.run(
                    [
                        self.cc_bin, '-std=c99', '-Wall', '-Wextra',
                        f'-I{src_dir}',
                        f'-DFSA_RB_ATOMIC_ROLLBACK={rb_flag}',
                        '-DFSA_RB_CHECK_CONFLICTS=0',
                        '-DFSA_RB_CHECK_INVARIANTS=0',
                        str(c_path), str(driver), '-o', str(exe),
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(bproc.returncode, 0, bproc.stderr)
                rproc = subprocess.run([str(exe)], capture_output=True, text=True, check=False)
                self.assertEqual(rproc.returncode, 0, rproc.stderr)
                rc_s, v0_s = rproc.stdout.strip().split()
                self.assertEqual(int(rc_s), -1)  # -FSA_ERR_OVERFLOW
                self.assertEqual(v0_s, expected_v0)


if __name__ == '__main__':
    unittest.main()
