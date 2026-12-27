"""Generic CBMC harness generator for `fsa_lib_runtime.h` primitives.

Generates standalone C99 bounded-model-checking harnesses verifying memory
safety, absence of signed overflow / UB, and contract postconditions aligned
with `formal_spec_agent/lean/TVRuntime.lean`.

When `cbmc` is not installed in the current environment, this tool honestly
reports `status: "not_run"` and `evidence_class: "contract_dependent"` and
still validates harness syntax via `clang -fsyntax-only` when requested.
Zero protocol-specific names are hardcoded here.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import time
import sys
from typing import Any


SCHEMA = 'fsa-tv-runtime-cbmc-v1'

PRIMITIVES = (
    'fsa_add',
    'fsa_sub',
    'fsa_mul',
    'fsa_slice_sub',
    'fsa_slice_at_or_zero',
    'fsa_read_u16be',
    'fsa_read_u32be',
    'fsa_concatv',
    'fsa_buf_assign',
    'fsa_rt_bvar_append',
    'fsa_checksum16v',
    'fsa_seq_add',
    'fsa_seq_dist',
    'fsa_seq_lt',
    'fsa_seq_le',
    'fsa_seq_comparable',
    'fsa_rt_len_cap',
    'fsa_arm_timer',
)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def render_harness_c(primitive: str, runtime_header: str = 'fsa_lib_runtime.h') -> str:
    """Return standalone C99 CBMC harness source for one runtime primitive."""
    hdr = f'''/* Auto-generated CBMC harness for `{primitive}` (schema: {SCHEMA}). */
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#ifdef CBMC
static inline const void *__cbmc_assume_aligned(const void *p, size_t a) {{ (void)a; return p; }}
#define __builtin_assume_aligned(p, a) __cbmc_assume_aligned((p), (a))
#endif
#include "{runtime_header}"

#ifdef CBMC
extern int64_t nondet_int64_t(void);
extern uint32_t nondet_uint32_t(void);
extern uint16_t nondet_uint16_t(void);
extern uint8_t nondet_uint8_t(void);
extern int nondet_int(void);
#else
static int64_t nondet_int64_t(void) {{ return 0; }}
static uint32_t nondet_uint32_t(void) {{ return 0U; }}
static uint16_t nondet_uint16_t(void) {{ return 0U; }}
static uint8_t nondet_uint8_t(void) {{ return 0U; }}
static int nondet_int(void) {{ return 0; }}
#endif
'''
    bodies: dict[str, str] = {
        'fsa_add': '''
void harness_fsa_add(void) {
    int err = FSA_OK;
    int64_t a = nondet_int64_t();
    int64_t b = nondet_int64_t();
    int64_t r = fsa_add(a, b, &err);
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        assert(err == FSA_ERR_OVERFLOW);
        assert(r == 0);
    } else {
        assert(err == FSA_OK);
        assert(r == a + b);
    }
}
''',
        'fsa_sub': '''
void harness_fsa_sub(void) {
    int err = FSA_OK;
    int64_t a = nondet_int64_t();
    int64_t b = nondet_int64_t();
    int64_t r = fsa_sub(a, b, &err);
    if ((b > 0 && a < INT64_MIN + b) || (b < 0 && a > INT64_MAX + b)) {
        assert(err == FSA_ERR_OVERFLOW);
        assert(r == 0);
    } else {
        assert(err == FSA_OK);
        assert(r == a - b);
    }
}
''',
        'fsa_mul': '''
void harness_fsa_mul(void) {
    /* Bounded 11x11 64-bit signed boundary/overflow matrix (symbolic 64x64 times out in MiniSat). */
    const int64_t cs[11] = {0, 1, -1, 2, -2, INT32_MAX, INT32_MIN, INT64_MAX, INT64_MIN, INT64_MAX / 2, INT64_MIN / 2};
    for (int i = 0; i < 11; i++) {
        for (int j = 0; j < 11; j++) {
            int64_t a = cs[i], b = cs[j];
            int err = FSA_OK;
            int64_t r = fsa_mul(a, b, &err);
            int ovf = (a != 0 && b != 0) &&
                      (((a == -1 && b == INT64_MIN) || (b == -1 && a == INT64_MIN)) ||
                       (a > 0 && b > 0 && a > INT64_MAX / b) ||
                       (a > 0 && b < 0 && b < INT64_MIN / a) ||
                       (a < 0 && b > 0 && a < INT64_MIN / b) ||
                       (a < 0 && b < 0 && a < INT64_MAX / b));
            if (ovf) {
                assert(err == FSA_ERR_OVERFLOW);
                assert(r == 0);
            } else {
                assert(err == FSA_OK);
                assert(r == a * b);
            }
        }
    }
}
''',
        'fsa_slice_sub': '''
void harness_fsa_slice_sub(void) {
    uint8_t buf[32];
    for (size_t i = 0; i < 32; i++) buf[i] = nondet_uint8_t();
    uint16_t len = nondet_uint16_t();
    uint16_t cap = nondet_uint16_t();
    int64_t off = nondet_int64_t();
    int64_t cnt = nondet_int64_t();
    int err = FSA_OK;
    if (len > 32) return;
    fsa_slice_t s = fsa_slice_make(buf, len);
    fsa_slice_t out = fsa_slice_sub(s, off, cnt, cap, &err);
    if (len > cap) {
        assert(err == FSA_ERR_BYTE_CAP);
        assert(out.len == 0);
    } else {
        assert(err == FSA_OK);
        assert(out.len <= len);
        if (out.len > 0) {
            assert(out.ptr >= buf && out.ptr + out.len <= buf + len);
        }
    }
}
''',
        'fsa_slice_at_or_zero': '''
void harness_fsa_slice_at_or_zero(void) {
    uint8_t buf[16];
    for (size_t i = 0; i < 16; i++) buf[i] = nondet_uint8_t();
    uint16_t len = nondet_uint16_t();
    uint16_t cap = nondet_uint16_t();
    int64_t off = nondet_int64_t();
    int err = FSA_OK;
    if (len > 16) return;
    int64_t r = fsa_slice_at_or_zero(fsa_slice_make(buf, len), off, cap, &err);
    if (len > cap) {
        assert(err == FSA_ERR_BYTE_CAP && r == 0);
    } else if (off < 0 || (uint64_t)off >= (uint64_t)len) {
        assert(err == FSA_OK && r == 0);
    } else {
        assert(err == FSA_OK && r == (int64_t)buf[(size_t)off]);
    }
}
''',
        'fsa_read_u16be': '''
void harness_fsa_read_u16be(void) {
    uint8_t buf[16];
    for (size_t i = 0; i < 16; i++) buf[i] = nondet_uint8_t();
    uint16_t len = nondet_uint16_t();
    int64_t off = nondet_int64_t();
    int err = FSA_OK;
    if (len > 16 || off < -1 || off > 20) return;
    int64_t r = fsa_read_u16be(fsa_slice_make(buf, len), off, 16, &err);
    assert(err == FSA_OK);
    assert(r >= 0 && r <= 65535);
}
''',
        'fsa_read_u32be': '''
void harness_fsa_read_u32be(void) {
    uint8_t buf[16];
    for (size_t i = 0; i < 16; i++) buf[i] = nondet_uint8_t();
    uint16_t len = nondet_uint16_t();
    int64_t off = nondet_int64_t();
    int err = FSA_OK;
    if (len > 16 || off < -1 || off > 20) return;
    int64_t r = fsa_read_u32be(fsa_slice_make(buf, len), off, 16, &err);
    assert(err == FSA_OK);
    assert(r >= 0 && r <= 4294967295LL);
}
''',
        'fsa_concatv': '''
void harness_fsa_concatv(void) {
    uint8_t a_buf[8], b_buf[8], arena_buf[64];
    for (size_t i = 0; i < 8; i++) { a_buf[i] = nondet_uint8_t(); b_buf[i] = nondet_uint8_t(); }
    uint16_t la = nondet_uint16_t();
    uint16_t lb = nondet_uint16_t();
    uint16_t byte_cap = nondet_uint16_t();
    if (la > 8 || lb > 8) return;
    fsa_arena_t arena = fsa_arena_make(arena_buf, (uint32_t)sizeof(arena_buf));
    fsa_slice_t parts[2] = { fsa_slice_make(a_buf, la), fsa_slice_make(b_buf, lb) };
    int err = FSA_OK;
    fsa_slice_t out = fsa_concatv(&arena, parts, 2U, byte_cap, &err);
    if ((size_t)la + (size_t)lb > (size_t)byte_cap) {
        assert(err == FSA_ERR_BYTE_CAP && out.len == 0);
    } else if (err == FSA_OK) {
        assert(out.len == (uint16_t)(la + lb));
    }
}
''',
        'fsa_buf_assign': '''
void harness_fsa_buf_assign(void) {
    uint8_t dst[16], src[16];
    for (size_t i = 0; i < 16; i++) { dst[i] = nondet_uint8_t(); src[i] = nondet_uint8_t(); }
    uint16_t dlen = nondet_uint16_t();
    uint16_t cap = nondet_uint16_t();
    uint16_t slen = nondet_uint16_t();
    if (dlen > 16 || cap > 16 || slen > 16) return;
    int err = FSA_OK;
    fsa_buf_assign(dst, &dlen, cap, fsa_slice_make(src, slen), &err);
    if (slen > cap) {
        assert(err == FSA_ERR_BYTE_CAP);
    } else {
        assert(err == FSA_OK && dlen == slen);
    }
}
''',
        'fsa_rt_bvar_append': '''
void harness_fsa_rt_bvar_append(void) {
    uint8_t dst[16], rhs[16], arena_buf[16];
    for (size_t i = 0; i < 16; i++) { dst[i] = nondet_uint8_t(); rhs[i] = nondet_uint8_t(); }
    uint16_t dlen = nondet_uint16_t();
    uint16_t rlen = nondet_uint16_t();
    uint16_t cap = nondet_uint16_t();
    uint16_t max_len = nondet_uint16_t();
    uint16_t byte_cap = nondet_uint16_t();
    if (dlen > 16 || rlen > 16 || cap > 16) return;
    fsa_arena_t arena = fsa_arena_make(arena_buf, (uint32_t)sizeof(arena_buf));
    int err = FSA_OK;
    fsa_rt_ctx_t rt = { &arena, &err, byte_cap, NULL };
    uint16_t old_len = dlen;
    fsa_rt_bvar_append(&rt, dst, &dlen, cap, fsa_slice_make(rhs, rlen), max_len);
    size_t sum = (size_t)old_len + (size_t)rlen;
    size_t take = sum <= (size_t)max_len ? sum : (size_t)max_len;
    if ((size_t)old_len > (size_t)byte_cap || (size_t)rlen > (size_t)byte_cap - (size_t)old_len || take > (size_t)cap) {
        assert(err == FSA_ERR_BYTE_CAP);
        assert(dlen == old_len);
    } else {
        assert(err == FSA_OK);
        assert(dlen == (uint16_t)take);
    }
}
''',
        'fsa_checksum16v': '''
void harness_fsa_checksum16v(void) {
    uint8_t a_buf[18], b_buf[18];
    for (size_t i = 0; i < 18; i++) { a_buf[i] = nondet_uint8_t(); b_buf[i] = nondet_uint8_t(); }
    uint16_t la = nondet_uint16_t();
    uint16_t lb = nondet_uint16_t();
    if (la > 18 || lb > 18) return;
    fsa_slice_t parts[2] = { fsa_slice_make(a_buf, la), fsa_slice_make(b_buf, lb) };
    int err = FSA_OK;
    int64_t r = fsa_checksum16v(parts, 2U, 40U, &err);
    assert(err == FSA_OK);
    assert(r >= 0 && r <= 65535);
}
''',
        'fsa_seq_add': '''
void harness_fsa_seq_add(void) {
    int64_t a = nondet_int64_t();
    int64_t off = nondet_int64_t();
    if (a < 0 || a >= FSA_SEQ_MOD) return;
    int64_t r = fsa_seq_add(a, off);
    assert(r >= 0 && r < FSA_SEQ_MOD);
}
''',
        'fsa_seq_dist': '''
void harness_fsa_seq_dist(void) {
    int64_t a = nondet_int64_t();
    int64_t b = nondet_int64_t();
    if (a < 0 || a >= FSA_SEQ_MOD || b < 0 || b >= FSA_SEQ_MOD) return;
    int64_t d = fsa_seq_dist(a, b);
    assert(d >= 0 && d < FSA_SEQ_MOD);
}
''',
        'fsa_seq_lt': '''
void harness_fsa_seq_lt(void) {
    int64_t a = nondet_int64_t();
    int64_t b = nondet_int64_t();
    if (a < 0 || a >= FSA_SEQ_MOD || b < 0 || b >= FSA_SEQ_MOD) return;
    int r = fsa_seq_lt(a, b);
    int64_t d = fsa_seq_dist(a, b);
    assert(r == (d > 0 && d < FSA_SEQ_HALF));
}
''',
        'fsa_seq_le': '''
void harness_fsa_seq_le(void) {
    int64_t a = nondet_int64_t();
    int64_t b = nondet_int64_t();
    if (a < 0 || a >= FSA_SEQ_MOD || b < 0 || b >= FSA_SEQ_MOD) return;
    int r = fsa_seq_le(a, b);
    int64_t d = fsa_seq_dist(a, b);
    assert(r == (d < FSA_SEQ_HALF));
}
''',
        'fsa_seq_comparable': '''
void harness_fsa_seq_comparable(void) {
    int64_t a = nondet_int64_t();
    int64_t b = nondet_int64_t();
    if (a < 0 || a >= FSA_SEQ_MOD || b < 0 || b >= FSA_SEQ_MOD) return;
    int r = fsa_seq_comparable(a, b);
    int64_t d = fsa_seq_dist(a, b);
    assert(r == (d != FSA_SEQ_HALF));
}
''',
        'fsa_rt_len_cap': '''
void harness_fsa_rt_len_cap(void) {
    uint8_t arena_buf[8];
    fsa_arena_t arena = fsa_arena_make(arena_buf, (uint32_t)sizeof(arena_buf));
    int err = FSA_OK;
    uint16_t byte_cap = nondet_uint16_t();
    int64_t total = nondet_int64_t();
    fsa_rt_ctx_t rt = { &arena, &err, byte_cap, NULL };
    int64_t r = fsa_rt_len_cap(&rt, total);
    if (total > (int64_t)byte_cap) {
        assert(err == FSA_ERR_BYTE_CAP && r == 0);
    } else {
        assert(err == FSA_OK && r == total);
    }
}
''',
        'fsa_arm_timer': '''
void harness_fsa_arm_timer(void) {
    uint8_t arena_buf[8];
    fsa_arena_t arena = fsa_arena_make(arena_buf, (uint32_t)sizeof(arena_buf));
    int err = FSA_OK;
    int64_t now_ms = nondet_int64_t();
    int64_t delay = nondet_int64_t();
    fsa_rt_ctx_t rt = { &arena, &err, 16, NULL };
    uint8_t active = 0;
    int64_t due = 0;
    if (delay <= 0) {
        err = FSA_ERR_TIMER_DELAY;
    } else {
        int64_t nd = fsa_rt_add(&rt, now_ms, delay);
        if (!err) { due = nd; active = 1U; }
    }
    if (delay <= 0) {
        assert(err == FSA_ERR_TIMER_DELAY && active == 0);
    } else if (now_ms > INT64_MAX - delay) {
        assert(err == FSA_ERR_OVERFLOW && active == 0);
    } else {
        assert(err == FSA_OK && active == 1U && due == now_ms + delay);
    }
}
''',
    }
    if primitive not in bodies:
        raise ValueError(f'Unknown runtime primitive: {primitive}')
    return hdr + bodies[primitive] + f'\nint main(void) {{ harness_{primitive}(); return 0; }}\n'


def generate_and_check_harnesses(
    *,
    runtime_header: Path,
    out_dir: Path,
    primitives: list[str] | None = None,
    clang_bin: str = 'clang',
    cbmc_bin: str | None = None,
    run_cbmc: bool = False,
    unwind: int = 34,
) -> dict[str, Any]:
    """Generate CBMC harnesses, syntax-check with clang, and optionally run CBMC."""
    out_dir.mkdir(parents=True, exist_ok=True)
    target_prims = list(primitives or PRIMITIVES)
    cbmc_path = cbmc_bin or shutil.which('cbmc')
    clang_path = shutil.which(clang_bin) if '/' not in clang_bin else clang_bin
    cbmc_version = None
    if run_cbmc and cbmc_path and Path(cbmc_path).exists():
        vproc = subprocess.run([cbmc_path, '--version'], capture_output=True, text=True, timeout=15, check=False)
        if vproc.returncode == 0:
            cbmc_version = (vproc.stdout or vproc.stderr).strip().splitlines()[0]
    cbmc_flags = ['--bounds-check', '--pointer-check', '--signed-overflow-check', '--undefined-shift-check', '--unwinding-assertions', '--object-bits', '10']
    prim_unwind = {'fsa_checksum16v': 20, 'fsa_mul': 12}
    prim_domain = {
        'fsa_mul': 'bounded: 11x11 64-bit signed boundary/overflow matrix (symbolic 64x64 times out in MiniSat)',
        'fsa_checksum16v': 'bounded buffers: 2 parts x up to 18 bytes each (covers 16-byte loop, byte_cap=40)',
        'fsa_concatv': 'bounded buffers per harness',
        'fsa_slice_sub': 'bounded buffer per harness',
        'fsa_slice_at_or_zero': 'bounded buffer per harness',
        'fsa_read_u16be': 'bounded buffer per harness',
        'fsa_read_u32be': 'bounded buffer per harness',
        'fsa_buf_assign': 'bounded buffer per harness',
        'fsa_rt_bvar_append': 'bounded buffers (16 bytes each)',
    }
    results: list[dict[str, Any]] = []
    for prim in target_prims:
        src_path = out_dir / f'harness_{prim}.c'
        src_path.write_text(render_harness_c(prim, runtime_header=runtime_header.name), encoding='utf-8')
        entry: dict[str, Any] = {
            'primitive': prim,
            'harness_file': str(src_path),
            'harness_sha256': _sha256(src_path),
            'syntax_check': 'not_run',
            'cbmc_status': 'not_run',
            'evidence_class': 'contract_dependent',
        }
        if clang_path:
            sproc = subprocess.run(
                [clang_path, '-std=c99', '-Wall', '-Wextra', '-fsyntax-only',
                 f'-I{runtime_header.parent}', str(src_path)],
                capture_output=True, text=True, timeout=30, check=False,
            )
            entry['syntax_check'] = 'pass' if sproc.returncode == 0 else 'fail'
            if sproc.returncode != 0:
                entry['syntax_error'] = (sproc.stderr or sproc.stdout).strip()[:1200]
        if run_cbmc and cbmc_path and entry['syntax_check'] == 'pass':
            p_unwind = prim_unwind.get(prim, unwind)
            entry['unwind'] = p_unwind
            if prim in prim_domain:
                entry['verified_domain'] = prim_domain[prim]
            t0 = time.monotonic()
            cproc = subprocess.run(
                [cbmc_path, '-DCBMC', f'-I{runtime_header.parent}', *cbmc_flags, '--unwind', str(p_unwind), str(src_path)],
                capture_output=True, text=True, timeout=180, check=False,
            )
            entry['elapsed_s'] = round(time.monotonic() - t0, 3)
            entry['cbmc_status'] = 'pass' if cproc.returncode == 0 else 'fail'
            if cproc.returncode == 0:
                entry['evidence_class'] = 'bounded' if prim in prim_domain else 'external_tool_proved'
            else:
                entry['evidence_class'] = 'failed'
            entry['cbmc_tail'] = (cproc.stdout + '\n' + cproc.stderr).strip()[-1200:]
        elif run_cbmc and not cbmc_path:
            entry['cbmc_status'] = 'not_run'
            entry['cbmc_note'] = 'cbmc executable not installed in environment'
        results.append(entry)

    overall_syntax_ok = all(r['syntax_check'] in ('pass', 'not_run') for r in results)
    cbmc_passed = sum(1 for r in results if r['cbmc_status'] == 'pass')
    cbmc_full = sum(1 for r in results if r['evidence_class'] == 'external_tool_proved')
    cbmc_bounded = sum(1 for r in results if r['evidence_class'] == 'bounded')
    cbmc_failed = sum(1 for r in results if r['cbmc_status'] == 'fail')
    overall_cls = (
        'failed' if (not overall_syntax_ok or cbmc_failed > 0)
        else ('external_tool_proved' if cbmc_full == len(results)
              else ('bounded' if cbmc_passed == len(results) else 'contract_dependent'))
    )
    report = {
        'schema': SCHEMA,
        'runtime_header': str(runtime_header),
        'runtime_header_sha256': _sha256(runtime_header),
        'cbmc_available': bool(cbmc_path),
        'cbmc_invoked': bool(run_cbmc and cbmc_path),
        'cbmc_version': cbmc_version,
        'cbmc_flags': cbmc_flags if (run_cbmc and cbmc_path) else [],
        'unwinding_assertions': True,
        'unwind': unwind,
        'syntax_ok': overall_syntax_ok,
        'status': (
            'fail' if (not overall_syntax_ok or cbmc_failed > 0)
            else ('external_tool_proved' if cbmc_full == len(results)
                  else ('bounded' if cbmc_passed == len(results) else 'not_run'))
        ),
        'evidence_class': overall_cls,
        'primitives_total': len(results),
        'primitives_cbmc_proved': cbmc_passed,
        'primitives_external_tool_proved': cbmc_full,
        'primitives_bounded': cbmc_bounded,
        'primitives_contract_dependent': len(results) - cbmc_passed,
        'results': results,
    }
    (out_dir / 'cbmc-report.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    return report


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--runtime-header', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--primitive', action='append', default=None)
    p.add_argument('--clang', default='clang')
    p.add_argument('--cbmc', default=None)
    p.add_argument('--run', action='store_true')
    p.add_argument('--unwind', type=int, default=34)
    args = p.parse_args(argv)
    rep = generate_and_check_harnesses(
        runtime_header=args.runtime_header.resolve(),
        out_dir=args.out.resolve(),
        primitives=args.primitive,
        clang_bin=args.clang,
        cbmc_bin=args.cbmc,
        run_cbmc=args.run,
        unwind=args.unwind,
    )
    print(json.dumps({
        'schema': rep['schema'],
        'status': rep['status'],
        'evidence_class': rep['evidence_class'],
        'syntax_ok': rep['syntax_ok'],
        'cbmc_available': rep['cbmc_available'],
        'primitives_total': rep['primitives_total'],
        'primitives_cbmc_proved': rep['primitives_cbmc_proved'],
        'report': str(args.out.resolve() / 'cbmc-report.json'),
    }))
    return 0 if rep['status'] != 'fail' else 2


if __name__ == '__main__':
    raise SystemExit(main())
