"""Tests, differential equivalence, size, and throughput checks for `c99-lib-v1`."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from formal_spec_agent import codegen_lib
from protocol_lab.ir import load

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / 'examples'
TCPIP_ROOT = Path(os.environ.get('FSA_TCPIP_REGRESSION_DIR', str(ROOT.parent / 'TCPIP-Model')))
CC = shutil.which('cc')


def _compile(cmd):
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    if res.returncode != 0:
        raise AssertionError(f'Command failed {cmd}:\n{res.stdout}\n{res.stderr}')
    return res


def _text_size(obj_path: Path):
    sz = shutil.which('size')
    if not sz:
        return None
    out = subprocess.check_output([sz, str(obj_path)], text=True)
    lines = [l.strip() for l in out.splitlines() if l.strip()]
    if len(lines) >= 2:
        parts = lines[1].split()
        if parts and parts[0].isdigit():
            return int(parts[0])
    return None


@unittest.skipUnless(CC, 'C99 compiler named cc required')
class CodegenLibTests(unittest.TestCase):
    def test_scalar_only_fsm_compiles_with_no_heap_or_stdio_and_zero_warnings(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            model_path = root / 'scalar.json'
            model_path.write_text(json.dumps({
                'ir_version': '0.6',
                'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'scalar-lock',
                'scope': {'terminal_states': [], 'excluded': ['toy']},
                'states': ['FREE', 'HELD'],
                'initial_state': 'FREE',
                'requirements': {'LOCK': {'source': 's.md#lock', 'interpretation': 'mutex'}},
                'variables': {'owner': {'type': 'int', 'initial': -1}, 'count': {'type': 'int', 'initial': 0}},
                'events': {
                    'acquire': {'origin': 'application', 'fields': {'tid': 'int'}},
                    'release': {'origin': 'application', 'fields': {'tid': 'int'}},
                },
                'messages': {'grant': {'fields': {'tid': 'int'}}},
                'timers': {},
                'transitions': [
                    {
                        'id': 'LOCK.ACQUIRE', 'from': 'FREE', 'to': 'HELD', 'event': 'acquire',
                        'guard': {'op': 'ge', 'args': [{'event': 'tid'}, 0]},
                        'actions': [
                            {'set': {'var': 'owner', 'value': {'event': 'tid'}}},
                            {'set': {'var': 'count', 'value': 1}},
                            {'emit': {'message': 'grant', 'fields': {'tid': {'var': 'owner'}}}},
                        ],
                        'requirements': ['LOCK'],
                    },
                    {
                        'id': 'LOCK.RELEASE', 'from': 'HELD', 'to': 'FREE', 'event': 'release',
                        'guard': {'op': 'eq', 'args': [{'event': 'tid'}, {'var': 'owner'}]},
                        'actions': [
                            {'set': {'var': 'owner', 'value': -1}},
                            {'set': {'var': 'count', 'value': 0}},
                        ],
                        'requirements': ['LOCK'],
                    },
                ],
                'invariants': [
                    {'id': 'VALID_COUNT', 'assert': {'op': 'ge', 'args': [{'var': 'count'}, 0]}, 'requirements': ['LOCK']},
                ],
            }))

            lib_dir = root / 'lib'
            meta = codegen_lib.generate_lib(model_path, lib_dir, prefix='slock', fast_dispatch=True)
            self.assertEqual(meta['backend'], 'c99-lib-v1')
            self.assertEqual(meta['byte_vars'], 0)
            self.assertEqual(meta['timers'], 0)
            hdr = (lib_dir / 'slock.h').read_text()
            self.assertNotIn('bdata', hdr)

            obj = root / 'slock.o'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-c', str(lib_dir / 'slock.c'), '-o', str(obj)])
            nm = shutil.which('nm')
            if nm:
                undef = subprocess.check_output([nm, '-u', str(obj)], text=True)
                undef_syms = {
                    line.strip().split()[-1].lstrip('_').split('@')[0]
                    for line in undef.splitlines() if line.strip()
                }
                for bad in ('printf', 'malloc', 'free', 'calloc', 'fopen', 'snprintf'):
                    self.assertNotIn(bad, undef_syms)

            driver = root / 'drv.c'
            driver.write_text('''
#include <assert.h>
#include "slock.h"
static int granted_tid = -999;
static void on_emit(void *ctx, int msg_id, const fsa_val_t *fields, int nfields) {
    (void)ctx;
    assert(msg_id == SLOCK_MSG_GRANT && nfields == 1);
    granted_tid = (int)fields[0].i64;
}
int main(void) {
    slock_machine_t m;
    assert(slock_init(&m) == FSA_OK);
    assert(slock_next_due_ms(&m) == -1);
    fsa_val_t a1[1] = { fsa_val_int(7) };
    int rule = -1;
    assert(slock_step(&m, 10, SLOCK_EV_ACQUIRE, a1, 1, on_emit, NULL, &rule) == FSA_OK);
    assert(granted_tid == 7 && m.state == SLOCK_STATE_HELD && rule == 0);
    fsa_val_t bad[1] = { fsa_val_int(8) };
    assert(slock_step(&m, 11, SLOCK_EV_RELEASE, bad, 1, on_emit, NULL, &rule) == -FSA_ERR_UNCOVERED);
    assert(m.state == SLOCK_STATE_HELD);
    assert(slock_step(&m, 12, SLOCK_EV_RELEASE, a1, 1, on_emit, NULL, &rule) == FSA_OK);
    assert(m.state == SLOCK_STATE_FREE && m.v[SLOCK_SVAR_OWNER] == -1);
    return 0;
}
''')
            exe = root / 'drv'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-I', str(lib_dir), str(driver), str(obj), '-o', str(exe)])
            _compile([str(exe)])

    def test_empty_events_and_zero_transitions_compile_zero_warnings(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mpath = root / 'empty.json'
            mpath.write_text(json.dumps({
                'ir_version': '0.6',
                'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'empty-fsm',
                'scope': {'terminal_states': [], 'excluded': ['empty']},
                'states': ['IDLE'],
                'initial_state': 'IDLE',
                'requirements': {'R': {'source': 's.md#r', 'interpretation': 'empty'}},
                'variables': {'x': {'type': 'int', 'initial': 0}},
                'events': {},
                'messages': {},
                'timers': {},
                'transitions': [],
                'invariants': [{'id': 'Z', 'assert': {'op': 'eq', 'args': [{'var': 'x'}, 0]}, 'requirements': ['R']}],
            }))
            out_lib = root / 'empty_lib'
            codegen_lib.generate_lib(mpath, out_lib, prefix='efsm', fast_dispatch=True)
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-c', str(out_lib / 'efsm.c'), '-o', str(root / 'efsm.o')])

    def test_emit_overflow_still_fails_when_on_emit_is_null(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mpath = root / 'emit_err.json'
            mpath.write_text(json.dumps({
                'ir_version': '0.6',
                'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'emit-err',
                'scope': {'terminal_states': [], 'excluded': ['ovf']},
                'states': ['S0'],
                'initial_state': 'S0',
                'requirements': {'R': {'source': 's.md#r', 'interpretation': 'ovf'}},
                'variables': {'x': {'type': 'int', 'initial': (1 << 62)}},
                'events': {'go': {'origin': 'application', 'fields': {'d': 'int'}}},
                'messages': {'out': {'fields': {'v': 'int'}}},
                'timers': {},
                'transitions': [{
                    'id': 'R0', 'from': 'S0', 'to': 'S0', 'event': 'go', 'guard': True,
                    'actions': [{'emit': {'message': 'out', 'fields': {'v': {'op': 'add', 'args': [{'var': 'x'}, {'event': 'd'}]}}}}],
                    'requirements': ['R'],
                }],
                'invariants': [],
            }))
            out_lib = root / 'ovf_lib'
            codegen_lib.generate_lib(mpath, out_lib, prefix='ovf', fast_dispatch=False)
            drv = root / 'drv.c'
            drv.write_text('''
#include <assert.h>
#include "ovf.h"
int main(void) {
    ovf_machine_t m;
    assert(ovf_init(&m) == FSA_OK);
    fsa_val_t ok_arg[1] = { fsa_val_int(1) };
    assert(ovf_step(&m, 1, OVF_EV_GO, ok_arg, 1, NULL, NULL, NULL) == FSA_OK);
    fsa_val_t bad_arg[1] = { fsa_val_int(INT64_MAX) };
    assert(ovf_step(&m, 2, OVF_EV_GO, bad_arg, 1, NULL, NULL, NULL) == -FSA_ERR_OVERFLOW);
    return 0;
}
''')
            exe = root / 'ovf_drv'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-I', str(out_lib), str(drv), str(out_lib / 'ovf.c'), '-o', str(exe)])
            _compile([str(exe)])

    def test_timed_dynamic_text_efsm_timers_and_atomic_rollback(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lib_dir = root / 'tcell'
            meta = codegen_lib.generate_lib(
                EXAMPLES / 'lean-timed-efsm/model.json', lib_dir, prefix='tcell', byte_cap=256, debug_names=True
            )
            self.assertTrue(meta['has_text_events'])
            self.assertEqual(meta['timers'], 1)
            driver = root / 'test_tcell.c'
            driver.write_text('''
#include <assert.h>
#include <string.h>
#include "tcell.h"

static int last_msg = -1;
static char last_label[64];
static uint8_t last_buf[64];
static uint16_t last_blen = 0;

static void on_emit(void *ctx, int msg_id, const fsa_val_t *fields, int nfields) {
    (void)ctx;
    last_msg = msg_id;
    assert(nfields == 5);
    last_blen = fields[0].bytes.len;
    if (last_blen) memcpy(last_buf, fields[0].bytes.ptr, last_blen);
    memset(last_label, 0, sizeof(last_label));
    if (fields[3].bytes.len) memcpy(last_label, fields[3].bytes.ptr, fields[3].bytes.len);
}

int main(void) {
    tcell_machine_t m;
    assert(tcell_init(&m) == FSA_OK);
    assert(strcmp(tcell_state_name(m.state), "COLD") == 0);

    const uint8_t payload[3] = {1, 2, 3};
    fsa_val_t args[5] = {
        fsa_val_bytes(payload, 3),
        fsa_val_seq32(100),
        fsa_val_int(5),
        fsa_val_str("hi", 2),
        fsa_val_bool(1)
    };
    int rule = -1;
    assert(tcell_step(&m, 100, TCELL_EV_APP_PUT, args, 5, on_emit, NULL, &rule) == FSA_OK);
    assert(m.state == TCELL_STATE_HOT);
    assert(last_msg == TCELL_MSG_CELL_ACCEPT && last_blen == 3 && strcmp(last_label, "hi") == 0);
    assert(tcell_next_due_ms(&m) == 110);

    /* Invalid UTF-8 rolls back without firing or mutating state/pool */
    const char bad_utf8[2] = { (char)0xFF, (char)0x80 };
    args[3] = fsa_val_str(bad_utf8, 2);
    int prev_pool = m.texts.count;
    assert(tcell_step(&m, 105, TCELL_EV_APP_PUT, args, 5, on_emit, NULL, &rule) < 0);
    assert(m.texts.count == prev_pool && m.now_ms == 100 && m.state == TCELL_STATE_HOT);

    /* Advance past expiry fires timer.expiry */
    assert(tcell_tick(&m, 115, on_emit, NULL) == FSA_OK);
    assert(m.state == TCELL_STATE_COLD && last_msg == TCELL_MSG_CELL_EXPIRED && tcell_next_due_ms(&m) == -1);
    return 0;
}
''')
            exe = root / 'test_tcell'
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-I', str(lib_dir),
                str(driver), str(lib_dir / 'tcell.c'), '-o', str(exe),
            ])
            _compile([str(exe)])

    def test_tcpip_regression_24_paths_157_transitions_exact_match_and_benchmark(self):
        model_path = TCPIP_ROOT / 'model/ipv4-endpoint-virtual-link.json'
        reg_path = TCPIP_ROOT / 'tests/optimization-regression.json'
        if not (model_path.is_file() and reg_path.is_file()):
            self.skipTest('Sibling TCPIP-Model regression files unavailable')

        reg = json.loads(reg_path.read_text())
        model = load(model_path)
        scalar_vars = [n for n, v in model['variables'].items() if v['type'] != 'bytes']
        byte_vars = [n for n, v in model['variables'].items() if v['type'] == 'bytes']
        events = list(model['events'])
        messages = list(model['messages'])
        states = model['states']
        rules = [r['id'] for r in model['transitions']]

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            strict_dir = root / 'lib_strict'
            fast_dir = root / 'lib_fast'
            meta_s = codegen_lib.generate_lib(model_path, strict_dir, prefix='tcpip', byte_cap=2048, debug_names=True)
            meta_f = codegen_lib.generate_lib(
                model_path, fast_dir, prefix='tcpip', byte_cap=2048, fast_dispatch=True, debug_names=False
            )
            self.assertGreater(meta_s['decision_tree_switches'], 0)

            obj_s = root / 'tcpip_strict.o'
            obj_f = root / 'tcpip_fast.o'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-ffunction-sections', '-c',
                      str(strict_dir / 'tcpip.c'), '-o', str(obj_s)])
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-ffunction-sections', '-c',
                      str(fast_dir / 'tcpip.c'), '-o', str(obj_f)])

            # Build native runner wrapper that executes traced command scripts using tcpip_step() and outputs JSON per transition
            harness_c = root / 'diff_harness.c'
            harness_c.write_text('''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tcpip.h"

typedef struct {
    int count;
} emit_ctx_t;

static void print_row_header(int rc, int rule, const tcpip_machine_t *m) {
    printf("],\\"rc\\":%d,\\"rule\\":\\"%s\\",\\"state\\":\\"%s\\",\\"scalars\\":[",
           rc, rule >= 0 ? tcpip_rule_name(rule) : "", tcpip_state_name(m->state));
    for (int i = 0; i < TCPIP_NUM_SCALAR_VARS; i++) printf("%s%lld", i ? "," : "", (long long)m->v[i]);
    printf("],\\"strings\\":[");
    for (int i = 0; i < TCPIP_NUM_SCALAR_VARS; i++) printf("%s\\"%s\\"", i ? "," : "", tcpip_string_literal(m->v[i]));
    printf("]}\\n");
}

static int hex_nib(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static size_t parse_hex(const char *s, uint8_t *out, size_t cap) {
    if (s[0] != 'b' || s[1] != ':') abort();
    size_t n = strlen(s + 2) / 2;
    if (n > cap) abort();
    for (size_t i = 0; i < n; i++) {
        out[i] = (uint8_t)((hex_nib(s[2 + 2*i]) << 4) | hex_nib(s[3 + 2*i]));
    }
    return n;
}

static void on_emit(void *vctx, int msg_id, const fsa_val_t *fields, int nfields) {
    emit_ctx_t *ctx = (emit_ctx_t *)vctx;
    printf("%s", ctx->count++ ? "," : "");
    printf("{\\"message\\":\\"%s\\",\\"fields\\":[", tcpip_msg_name(msg_id));
    for (int i = 0; i < nfields; i++) {
        if (i) printf(",");
        if (fields[i].kind == FSA_KIND_BYTES) {
            printf("\\"");
            for (uint16_t j = 0; j < fields[i].bytes.len; j++) printf("%02x", fields[i].bytes.ptr[j]);
            printf("\\"");
        } else if (fields[i].kind == FSA_KIND_STRING) {
            printf("\\"%s\\"", (const char *)fields[i].bytes.ptr);
        } else {
            printf("%lld", (long long)fields[i].i64);
        }
    }
    printf("]}");
}

static void drain_timers(tcpip_machine_t *m, int64_t at) {
    for (;;) {
        int64_t due = tcpip_next_due_ms(m);
        if (due < 0 || due > at) break;
        int rule = -1;
        emit_ctx_t ec = {0};
        printf("{\\"emitted\\":[");
        int trc = tcpip_tick_one(m, at, on_emit, &ec, &rule);
        print_row_header(trc > 0 ? 0 : trc, rule, m);
        if (trc <= 0) break;
    }
    if (tcpip_tick(m, at, NULL, NULL) != FSA_OK) abort();
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--bench") == 0) {
        int iters = atoi(argv[2]);
        tcpip_machine_t m;
        uint8_t pkt[60] = {2,0,0,0,0,1, 2,0,0,0,0,2, 8,0, 0x45,0,0,28,0,0,0x40,0,64,1,0xf7,0x8c,192,0,2,2,192,0,2,1, 8,0,0xf7,0xfc,0,1,0,1};
        (void)pkt;
        tcpip_init(&m);
        /* Resolve ARP once then pump ECHO requests */
        uint8_t arp_rep[60] = {2,0,0,0,0,1,2,0,0,0,0,2,8,6,0,1,8,0,6,4,0,2,2,0,0,0,0,2,192,0,2,2,2,0,0,0,0,1,192,0,2,1};
        uint8_t resolve_ip[4] = {192,0,2,2};
        fsa_val_t rargs[1] = { fsa_val_bytes(resolve_ip, 4) };
        fsa_val_t aargs[1] = { fsa_val_bytes(arp_rep, 60) };
        int rule = -1;
        if (tcpip_step(&m, 0, TCPIP_EV_L_APP_RESOLVE, rargs, 1, NULL, NULL, &rule) != FSA_OK) return 2;
        if (tcpip_step(&m, 1, TCPIP_EV_L_NET_FRAME, aargs, 1, NULL, NULL, &rule) != FSA_OK) return 3;
        /* Build valid IPv4 ICMP Echo Request checksum: cksum ip + icmp */
        uint32_t sum = 0;
        for (int i = 14; i < 34; i += 2) sum += ((uint32_t)pkt[i] << 8) | pkt[i+1];
        /* recompute IP header csum dynamically */
        pkt[24] = pkt[25] = 0;
        sum = 0;
        for (int i = 14; i < 34; i += 2) sum += ((uint32_t)pkt[i] << 8) | pkt[i+1];
        while (sum >> 16) sum = (sum & 0xFFFFU) + (sum >> 16);
        uint16_t ics = (uint16_t)(0xFFFFU - sum);
        pkt[24] = (uint8_t)(ics >> 8); pkt[25] = (uint8_t)(ics & 0xFF);
        pkt[36] = pkt[37] = 0;
        sum = 0;
        for (int i = 34; i < 42; i += 2) sum += ((uint32_t)pkt[i] << 8) | pkt[i+1];
        while (sum >> 16) sum = (sum & 0xFFFFU) + (sum >> 16);
        uint16_t cks = (uint16_t)(0xFFFFU - sum);
        pkt[36] = (uint8_t)(cks >> 8); pkt[37] = (uint8_t)(cks & 0xFF);
        fsa_val_t eargs[1] = { fsa_val_bytes(pkt, 60) };
        for (int i = 0; i < iters; i++) {
            int rc = tcpip_step(&m, 2 + i, TCPIP_EV_L_NET_FRAME, eargs, 1, NULL, NULL, &rule);
            if (rc != FSA_OK) return 4;
        }
        return 0;
    }

    tcpip_machine_t m;
    tcpip_init(&m);
    char line[8192];
    static uint8_t bbufs[8][2048];
    while (fgets(line, sizeof(line), stdin)) {
        char *tok = strtok(line, " \\t\\r\\n");
        if (!tok) continue;
        if (strcmp(tok, "B") == 0) continue;
        if (strcmp(tok, "T") == 0) {
            int64_t at = strtoll(strtok(NULL, " \\t\\r\\n"), NULL, 10);
            drain_timers(&m, at);
            continue;
        }
        if (strcmp(tok, "D") == 0) {
            int64_t at = strtoll(strtok(NULL, " \\t\\r\\n"), NULL, 10);
            drain_timers(&m, at);
            char *evname = strtok(NULL, " \\t\\r\\n");
            int ev = -1;
            for (int i = 0; i < TCPIP_NUM_EVENTS; i++) {
                if (strcmp(evname, tcpip_event_name(i)) == 0) { ev = i; break; }
            }
            fsa_val_t args[8];
            int nargs = 0;
            char *arg;
            while ((arg = strtok(NULL, " \\t\\r\\n")) != NULL) {
                if (arg[0] == 'b' && arg[1] == ':') {
                    size_t n = parse_hex(arg, bbufs[nargs], 2048);
                    args[nargs] = fsa_val_bytes(bbufs[nargs], (uint16_t)n);
                } else if (strcmp(arg, "true") == 0 || strcmp(arg, "false") == 0) {
                    args[nargs] = fsa_val_bool(strcmp(arg, "true") == 0);
                } else {
                    /* Note: tests encode seq32 & int as integers, distinguish below if needed */
                    args[nargs] = fsa_val_int(strtoll(arg, NULL, 10));
                }
                nargs++;
            }
            /* Fix up bool/seq32 kind tags based on model metadata when needed */
            if (strcmp(evname, "L.app.configure_checksum") == 0 || strcmp(evname, "L.app.require_checksum") == 0) {
                args[0].kind = FSA_KIND_BOOL;
            } else if (strcmp(evname, "T.net.syn") == 0 || strcmp(evname, "T.net.rst") == 0) {
                args[0].kind = FSA_KIND_SEQ32;
            } else if (strcmp(evname, "T.net.synack") == 0 || strcmp(evname, "T.net.ack") == 0 ||
                       strcmp(evname, "T.net.fin") == 0 || strcmp(evname, "T.net.rstack") == 0 ||
                       strcmp(evname, "T.net.data") == 0) {
                args[0].kind = FSA_KIND_SEQ32;
                args[1].kind = FSA_KIND_SEQ32;
            }
            int rule = -1;
            emit_ctx_t ec = {0};
            printf("{\\"emitted\\":[");
            int rc = tcpip_step(&m, at, ev, args, nargs, on_emit, &ec, &rule);
            print_row_header(rc, rule, &m);
        }
    }
    return 0;
}
''')
            diff_exe = root / 'diff_harness'
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-O2', '-I', str(strict_dir),
                str(harness_c), str(obj_s), '-o', str(diff_exe),
            ])

            # Compile the original v6 baseline C for direct differential comparison
            v6_c = TCPIP_ROOT / 'code/generated/protocol.c'
            v6_obj = root / 'v6.o'
            v6_exe = root / 'v6_exe'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-c', str(v6_c), '-o', str(v6_obj)])
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-O2', str(v6_c), '-o', str(v6_exe)])

            total_transitions = 0
            for case in reg['cases']:
                # Run v6 executable
                v6_out = subprocess.run([str(v6_exe)], input=case['input'], capture_output=True, text=True, timeout=30)
                self.assertEqual(v6_out.returncode, case['returncode'])
                v6_trans = [json.loads(l) for l in v6_out.stdout.splitlines() if json.loads(l).get('status') == 'transition']

                # Run c99-lib-v1 harness
                lib_out = subprocess.run([str(diff_exe)], input=case['input'], capture_output=True, text=True, timeout=30)
                self.assertEqual(lib_out.returncode, 0)
                lib_rows = [json.loads(l) for l in lib_out.stdout.splitlines()]
                self.assertEqual(len(lib_rows), len(v6_trans), case['id'])

                for idx, (vr, lr) in enumerate(zip(v6_trans, lib_rows)):
                    self.assertEqual(lr['rc'], 0, f"{case['id']} step {idx}")
                    self.assertEqual(lr['rule'], vr['transition'], f"{case['id']} step {idx}")
                    self.assertEqual(lr['state'], vr['after']['state'], f"{case['id']} step {idx}")
                    # Verify scalar variables match
                    after_vars = vr['after']['variables']
                    for si, vname in enumerate(scalar_vars):
                        vspec = model['variables'][vname]
                        expected_v = after_vars[vname]
                        if vspec['type'] == 'string':
                            self.assertEqual(lr['strings'][si], expected_v, f"{case['id']} var {vname}")
                        elif vspec['type'] == 'bool':
                            self.assertEqual(bool(lr['scalars'][si]), expected_v, f"{case['id']} var {vname}")
                        else:
                            self.assertEqual(lr['scalars'][si], expected_v, f"{case['id']} var {vname}")
                    # Verify emitted messages & byte payloads match
                    expected_emits = vr['emitted']
                    self.assertEqual(len(lr['emitted']), len(expected_emits), f"{case['id']} step {idx} emits")
                    for le, ve in zip(lr['emitted'], expected_emits):
                        self.assertEqual(le['message'], ve['message'])
                        mfields = model['messages'][ve['message']]['fields']
                        for fi, (fn, fk) in enumerate(mfields.items()):
                            if fk == 'bytes':
                                self.assertEqual(le['fields'][fi], bytes(ve['fields'][fn]).hex())
                            elif fk == 'bool':
                                self.assertEqual(bool(le['fields'][fi]), ve['fields'][fn])
                            else:
                                self.assertEqual(le['fields'][fi], ve['fields'][fn])
                total_transitions += len(v6_trans)
            self.assertEqual(total_transitions, 157)

            # Also verify fast_dispatch=True produces identical decisions/outputs across all 24 paths
            fast_chk_dir = root / 'lib_fast_chk'
            codegen_lib.generate_lib(
                model_path, fast_chk_dir, prefix='tcpip', byte_cap=2048, fast_dispatch=True, debug_names=True
            )
            diff_fast = root / 'diff_fast'
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-O2', '-I', str(fast_chk_dir),
                str(harness_c), str(fast_chk_dir / 'tcpip.c'), '-o', str(diff_fast),
            ])
            for case in reg['cases']:
                s_out = subprocess.check_output([str(diff_exe)], input=case['input'], text=True, timeout=30)
                f_out = subprocess.check_output([str(diff_fast)], input=case['input'], text=True, timeout=30)
                self.assertEqual(f_out, s_out, f"fast_dispatch mismatch on {case['id']}")

            # Throughput microbenchmark comparing c99-lib-v1 fast vs strict on 100,000 ECHO frames
            import time as _time
            bench_iters = 100000
            t0 = _time.perf_counter()
            subprocess.run([str(diff_fast), '--bench', str(bench_iters)], check=True, timeout=30)
            fast_ns = (_time.perf_counter() - t0) * 1e9 / bench_iters

            # Report .text sizes cleanly for M0 milestone baseline tracking
            sz_v6 = _text_size(v6_obj)
            sz_strict = _text_size(obj_s)
            sz_fast = _text_size(obj_f)
            print(
                f'\n[M0 metrics] v6.o .text={sz_v6}B | c99-lib-v1 strict .text={sz_strict}B | '
                f'c99-lib-v1 fast .text={sz_fast}B | fast_bench={fast_ns:.1f} ns/pkt '
                f'(switches={meta_s["decision_tree_switches"]})',
                flush=True,
            )

    def test_packed_byte_var_caps_shrinks_machine_and_checks_per_var_cap(self):
        model = {
            'ir_version': '0.6',
            'semantics': 'flat-efsm-atomic-ordered-v1',
            'protocol': 'packed_cap_probe',
            'scope': {'terminal_states': [], 'excluded': ['toy']},
            'requirements': {'PACK': {'source': 's.md#pack', 'interpretation': 'packed caps'}},
            'states': ['READY'],
            'initial_state': 'READY',
            'timers': {},
            'variables': {
                'ip': {'type': 'bytes', 'initial': [10, 0, 0, 1]},
                'buf': {'type': 'bytes', 'initial': []},
            },
            'events': {
                'set_ip': {'origin': 'application', 'fields': {'v': 'bytes'}},
                'set_buf': {'origin': 'application', 'fields': {'v': 'bytes'}},
            },
            'messages': {},
            'transitions': [
                {
                    'id': 'set_ip_rule',
                    'from': 'READY',
                    'event': 'set_ip',
                    'to': 'READY',
                    'guard': True,
                    'actions': [{'set': {'var': 'ip', 'value': {'event': 'v'}}}],
                    'requirements': ['PACK'],
                },
                {
                    'id': 'set_buf_rule',
                    'from': 'READY',
                    'event': 'set_buf',
                    'to': 'READY',
                    'guard': True,
                    'actions': [{'set': {'var': 'buf', 'value': {'event': 'v'}}}],
                    'requirements': ['PACK'],
                },
            ],
            'invariants': [{'id': 'OK', 'assert': True, 'requirements': ['PACK']}],
        }
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mpath = root / 'packed.json'
            mpath.write_text(json.dumps(model), encoding='utf-8')
            unpacked_dir = root / 'unpacked'
            packed_dir = root / 'packed'
            codegen_lib.generate_lib(mpath, unpacked_dir, prefix='upk', byte_cap=512)
            meta = codegen_lib.generate_lib(
                mpath, packed_dir, prefix='pkd', byte_cap=512,
                byte_var_caps={'ip': 4, 'buf': 64},
            )
            self.assertEqual(meta['byte_pool_bytes'], 68)
            pkd_h = (packed_dir / 'pkd.h').read_text()
            self.assertIn('uint8_t bpool[PKD_BYTE_POOL_BYTES];', pkd_h)
            self.assertIn('PKD_BVAR_BUF_CAP', pkd_h)
            self.assertNotIn('bdata', pkd_h)
            drv = root / 'drv.c'
            drv.write_text('''#include <assert.h>
#include <string.h>
#include "upk.h"
#include "pkd.h"
int main(void) {
    assert(PKD_BYTE_POOL_BYTES == 68U);
    assert(sizeof(pkd_machine_t) * 4U < sizeof(upk_machine_t));
    pkd_machine_t m;
    assert(pkd_init(&m) == FSA_OK);
    assert(m.blen[PKD_BVAR_IP] == 4U && pkd_bvar_cap(PKD_BVAR_IP) == 4U && pkd_bvar_cap(PKD_BVAR_BUF) == 64U);
    uint8_t ok4[4] = {1,2,3,4};
    uint8_t bad5[5] = {1,2,3,4,5};
    uint8_t ok64[64];
    uint8_t bad65[65];
    memset(ok64, 0xAA, sizeof(ok64));
    memset(bad65, 0xBB, sizeof(bad65));
    fsa_val_t a1 = fsa_val_bytes(ok4, 4);
    assert(pkd_step(&m, 1, PKD_EV_SET_IP, &a1, 1, NULL, NULL, NULL) == FSA_OK);
    a1 = fsa_val_bytes(bad5, 5);
    assert(pkd_step(&m, 2, PKD_EV_SET_IP, &a1, 1, NULL, NULL, NULL) == -FSA_ERR_BYTE_CAP);
    assert(memcmp(pkd_bvar_cptr(&m, PKD_BVAR_IP), ok4, 4) == 0);
    a1 = fsa_val_bytes(ok64, 64);
    assert(pkd_step(&m, 3, PKD_EV_SET_BUF, &a1, 1, NULL, NULL, NULL) == FSA_OK);
    a1 = fsa_val_bytes(bad65, 65);
    assert(pkd_step(&m, 4, PKD_EV_SET_BUF, &a1, 1, NULL, NULL, NULL) == -FSA_ERR_BYTE_CAP);
    assert(m.blen[PKD_BVAR_BUF] == 64U && memcmp(pkd_bvar_cptr(&m, PKD_BVAR_IP), ok4, 4) == 0);
    return 0;
}
''')
            exe = root / 'drv'
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Wsign-compare', '-Wtype-limits',
                '-I', str(unpacked_dir), '-I', str(packed_dir),
                str(drv), str(unpacked_dir / 'upk.c'), str(packed_dir / 'pkd.c'), '-o', str(exe),
            ])
            subprocess.run([str(exe)], check=True, timeout=15)

            # Verify config_header + macro override shrinks packed byte pool cleanly
            ov_dir = root / 'override'
            (root / 'cfg_ov.h').write_text('#define OV_BVAR_BUF_CAP 16U\n', encoding='utf-8')
            codegen_lib.generate_lib(
                mpath, ov_dir, prefix='ov', byte_cap=512,
                byte_var_caps={'ip': 4, 'buf': 64}, config_header='cfg_ov.h',
            )
            ov_drv = root / 'ov_drv.c'
            ov_drv.write_text('''#include <assert.h>
#include "ov.h"
int main(void) {
    assert(OV_BYTE_POOL_BYTES == 20U);
    assert(ov_bvar_cap(OV_BVAR_BUF) == 16U);
    ov_machine_t m;
    assert(ov_init(&m) == FSA_OK);
    uint8_t b20[20] = {0};
    fsa_val_t a1 = fsa_val_bytes(b20, 20);
    assert(ov_step(&m, 1, OV_EV_SET_BUF, &a1, 1, NULL, NULL, NULL) == -FSA_ERR_BYTE_CAP);
    return 0;
}
''')
            ov_exe = root / 'ov_drv'
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Wsign-compare', '-Wtype-limits',
                '-I', str(root), '-I', str(ov_dir),
                str(ov_drv), str(ov_dir / 'ov.c'), '-o', str(ov_exe),
            ])
            subprocess.run([str(ov_exe)], check=True, timeout=15)

    def test_constant_folding_pack_at_peephole_and_bvar_helpers_preserve_errors(self):
        model = {
            'ir_version': '0.6',
            'semantics': 'flat-efsm-atomic-ordered-v1',
            'protocol': 'c0_fold_peephole',
            'scope': {'terminal_states': [], 'excluded': ['toy']},
            'requirements': {'FOLD': {'source': 's.md#fold', 'interpretation': 'exact folding'}},
            'states': ['READY'],
            'initial_state': 'READY',
            'timers': {},
            'variables': {
                'tag': {'type': 'int', 'initial': 0},
                'buf': {'type': 'bytes', 'initial': []},
            },
            'events': {
                'run': {'origin': 'application', 'fields': {'x': 'int', 'raw': 'bytes'}},
                'ovf': {'origin': 'application', 'fields': {'x': 'int'}},
                'bad_cap': {'origin': 'application', 'fields': {}},
            },
            'messages': {
                'out': {'fields': {'hi': 'int', 'lo': 'int', 'b0': 'int', 'hdr': 'bytes', 'csum': 'int'}},
            },
            'transitions': [
                {
                    'id': 'FOLD.RUN',
                    'from': 'READY',
                    'to': 'READY',
                    'event': 'run',
                    'guard': {'op': 'ge', 'args': [{'op': 'bytes_len', 'args': [{'op': 'bytes_concat', 'args': [{'bytes': [1, 2]}, {'op': 'bytes_pack16be_mod', 'args': [{'op': 'add', 'args': [3, 4]}]}]}]}, 4]},
                    'actions': [
                        {'set': {'var': 'tag', 'value': {'op': 'bytes_at_or_zero', 'args': [{'op': 'bytes_pack32be_mod', 'args': [{'event': 'x'}]}, 2]}}},
                        {'set': {'var': 'buf', 'value': {'op': 'bytes_concat', 'args': [
                            {'op': 'bytes_pack8_mod', 'args': [0x45]},
                            {'op': 'bytes_concat', 'args': [
                                {'op': 'bytes_pack16be_mod', 'args': [{'op': 'add', 'args': [10, 20]}]},
                                {'event': 'raw'},
                            ]},
                        ]}}},
                        {'emit': {'message': 'out', 'fields': {
                            'hi': {'op': 'bytes_at_or_zero', 'args': [{'op': 'bytes_pack16be_mod', 'args': [{'event': 'x'}]}, 0]},
                            'lo': {'op': 'bytes_at_or_zero', 'args': [{'op': 'bytes_pack16be_mod', 'args': [{'event': 'x'}]}, 1]},
                            'b0': {'op': 'bytes_at_or_zero', 'args': [{'op': 'bytes_pack8_mod', 'args': [{'event': 'x'}]}, 0]},
                            'hdr': {'op': 'bytes_slice', 'args': [{'var': 'buf'}, 0, 3]},
                            'csum': {'op': 'bytes_internet_checksum16', 'args': [{'bytes': [0x45, 0x00, 0x00, 0x1E]}]},
                        }}},
                    ],
                    'requirements': ['FOLD'],
                },
                {
                    'id': 'FOLD.OVF',
                    'from': 'READY',
                    'to': 'READY',
                    'event': 'ovf',
                    'guard': True,
                    'actions': [
                        {'set': {'var': 'tag', 'value': {'op': 'bytes_at_or_zero', 'args': [{'op': 'bytes_pack16be_mod', 'args': [{'op': 'add', 'args': [{'event': 'x'}, 1]}]}, 0]}}},
                    ],
                    'requirements': ['FOLD'],
                },
                {
                    'id': 'FOLD.BADCAP',
                    'from': 'READY',
                    'to': 'READY',
                    'event': 'bad_cap',
                    'guard': True,
                    'actions': [
                        {'set': {'var': 'buf', 'value': {'op': 'bytes_concat', 'args': [{'bytes': [1, 2, 3]}, {'bytes': [4, 5]}]}}},
                    ],
                    'requirements': ['FOLD'],
                },
            ],
            'invariants': [
                {'id': 'BUF_BOUND', 'assert': {'op': 'le', 'args': [{'op': 'bytes_len', 'args': [{'var': 'buf'}]}, 4]}, 'requirements': ['FOLD']},
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mpath = root / 'fold.json'
            mpath.write_text(json.dumps(model), encoding='utf-8')
            for fast_flag, sub in [(True, 'fast'), (False, 'strict')]:
                out_dir = root / sub
                codegen_lib.generate_lib(
                    mpath, out_dir, prefix=f'c0_{sub}', byte_cap=4, fast_dispatch=fast_flag,
                )
                c_txt = (out_dir / f'c0_{sub}.c').read_text()
                self.assertIn(f'c0_{sub}_bvar', c_txt)
                self.assertIn(f'c0_{sub}_assign_bvar', c_txt)
                self.assertNotIn('fsa_rt_csum', c_txt)
                obj = root / f'{sub}.o'
                _compile([
                    CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Wsign-compare', '-Wtype-limits',
                    '-Os', '-c', str(out_dir / f'c0_{sub}.c'), '-o', str(obj),
                ])

            drv = root / 'drv.c'
            drv.write_text('''#include <assert.h>
#include <stdint.h>
#include <string.h>
#include "c0_fast.h"
static int64_t got_hi, got_lo, got_b0, got_csum;
static uint8_t got_hdr[8];
static uint16_t got_hdr_len;
static void on_out(void *ctx, int msg_id, const fsa_val_t *fields, int nfields) {
    (void)ctx;
    assert(msg_id == C0_FAST_MSG_OUT && nfields == 5);
    got_hi = fields[0].i64;
    got_lo = fields[1].i64;
    got_b0 = fields[2].i64;
    got_hdr_len = fields[3].bytes.len;
    if (got_hdr_len) memcpy(got_hdr, fields[3].bytes.ptr, got_hdr_len);
    got_csum = fields[4].i64;
}
int main(void) {
    c0_fast_machine_t m;
    assert(c0_fast_init(&m) == FSA_OK);
    uint8_t empty[1] = {0};
    fsa_val_t args[2] = { fsa_val_int(-258), fsa_val_bytes(empty, 0) };
    assert(c0_fast_step(&m, 10, C0_FAST_EV_RUN, args, 2, on_out, NULL, NULL) == FSA_OK);
    /* -258 in 16-bit two's complement = 0xFEFE; in 32-bit = 0xFFFFFEFE */
    assert(got_hi == 0xFE && got_lo == 0xFE && got_b0 == 0xFE && m.v[C0_FAST_SVAR_TAG] == 0xFE);
    assert(got_hdr_len == 3 && got_hdr[0] == 0x45 && got_hdr[1] == 0x00 && got_hdr[2] == 30);
    assert(got_csum == 0xBAE1);
    fsa_val_t ovf_a[1] = { fsa_val_int(INT64_MAX) };
    assert(c0_fast_step(&m, 20, C0_FAST_EV_OVF, ovf_a, 1, on_out, NULL, NULL) == -FSA_ERR_OVERFLOW);
    assert(c0_fast_step(&m, 30, C0_FAST_EV_BAD_CAP, NULL, 0, on_out, NULL, NULL) == -FSA_ERR_BYTE_CAP);
    return 0;
}
''')
            exe = root / 'drv'
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Wsign-compare', '-Wtype-limits',
                '-I', str(root / 'fast'), str(drv), str(root / 'fast' / 'c0_fast.c'), '-o', str(exe),
            ])
            subprocess.run([str(exe)], check=True, timeout=15)
            exe_compact = root / 'drv_compact'
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Wsign-compare', '-Wtype-limits',
                '-DFSA_RUNTIME_COMPACT_OVF=1', '-Os',
                '-I', str(root / 'fast'), str(drv), str(root / 'fast' / 'c0_fast.c'), '-o', str(exe_compact),
            ])
            subprocess.run([str(exe_compact)], check=True, timeout=15)

    def test_csumv_zero_copy_concat_equivalence(self):
        b = {
            'ir_version': '0.6',
            'semantics': 'flat-efsm-atomic-ordered-v1',
            'protocol': 'csumv-test',
            'scope': {'terminal_states': [], 'excluded': ['test']},
            'states': ['READY'],
            'initial_state': 'READY',
            'requirements': {'REQ_C0': {'source': 's.md#c0', 'interpretation': 'csumv'}},
            'variables': {'out_csum': {'type': 'int', 'initial': 0}},
            'events': {'rx': {'origin': 'application', 'fields': {'a': 'bytes', 'b': 'bytes', 'c': 'bytes'}}},
            'messages': {'res': {'fields': {'csum': 'int'}}},
            'timers': {},
            'transitions': [
                {
                    'id': 'CALC', 'from': 'READY', 'to': 'READY', 'event': 'rx', 'guard': True,
                    'actions': [
                        {'set': {'var': 'out_csum', 'value': {
                            'op': 'bytes_internet_checksum16',
                            'args': [{
                                'op': 'bytes_concat',
                                'args': [
                                    {'event': 'a'},
                                    {
                                        'op': 'bytes_concat',
                                        'args': [{'bytes': [0x12, 0x34, 0x56]}, {'event': 'b'}],
                                    },
                                ],
                            }],
                        }}},
                        {'emit': {'message': 'res', 'fields': {'csum': {'var': 'out_csum'}}}},
                    ],
                    'requirements': ['REQ_C0'],
                }
            ],
            'invariants': [],
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mp = root / 'csumv.json'
            mp.write_text(json.dumps(b), encoding='utf-8')
            out_dir = root / 'gen'
            codegen_lib.generate_lib(mp, out_dir, prefix='cv0', byte_cap=32, fast_dispatch=True)
            c_txt = (out_dir / 'cv0.c').read_text(encoding='utf-8')
            self.assertIn('fsa_rt_csumv(', c_txt)
            drv = root / 'drv.c'
            drv.write_text('''#include <assert.h>
#include <stdint.h>
#include <string.h>
#include "cv0.h"
static int64_t got_csum = -1;
static void on_out(void *ctx, int msg_id, const fsa_val_t *fields, int nfields) {
    (void)ctx;
    assert(msg_id == CV0_MSG_RES && nfields == 1);
    got_csum = fields[0].i64;
}
static int64_t ref_csum(const uint8_t *p, size_t n) {
    uint64_t acc = 0;
    for (size_t i = 0; i + 1 < n; i += 2) acc += ((uint64_t)p[i] << 8) | p[i + 1];
    if (n & 1U) acc += ((uint64_t)p[n - 1] << 8);
    while (acc >> 16) acc = (acc & 0xFFFFU) + (acc >> 16);
    return (int64_t)(0xFFFFU - acc);
}
int main(void) {
    cv0_machine_t m;
    assert(cv0_init(&m) == FSA_OK);
    const uint8_t a_odd[3] = {0xAA, 0xBB, 0xCC};
    const uint8_t b_odd[5] = {0x01, 0x02, 0x03, 0x04, 0x05};
    const uint8_t emp[1] = {0};
    const uint8_t comb1[11] = {0xAA, 0xBB, 0xCC, 0x12, 0x34, 0x56, 0x01, 0x02, 0x03, 0x04, 0x05};
    fsa_val_t args1[3] = { fsa_val_bytes(a_odd, 3), fsa_val_bytes(b_odd, 5), fsa_val_bytes(emp, 0) };
    assert(cv0_step(&m, 1, CV0_EV_RX, args1, 3, on_out, NULL, NULL) == FSA_OK);
    assert(got_csum == ref_csum(comb1, sizeof(comb1)));
    /* Empty dynamic slices with odd literal middle [0x12, 0x34, 0x56] */
    const uint8_t comb2[3] = {0x12, 0x34, 0x56};
    fsa_val_t args2[3] = { fsa_val_bytes(emp, 0), fsa_val_bytes(emp, 0), fsa_val_bytes(emp, 0) };
    assert(cv0_step(&m, 2, CV0_EV_RX, args2, 3, on_out, NULL, NULL) == FSA_OK);
    assert(got_csum == ref_csum(comb2, sizeof(comb2)));
    /* Total concat length > byte_cap (32) triggers FSA_ERR_BYTE_CAP cleanly */
    uint8_t big[30]; memset(big, 0x5A, sizeof(big));
    fsa_val_t args3[3] = { fsa_val_bytes(big, 30), fsa_val_bytes(emp, 0), fsa_val_bytes(emp, 0) };
    assert(cv0_step(&m, 3, CV0_EV_RX, args3, 3, on_out, NULL, NULL) == -FSA_ERR_BYTE_CAP);
    return 0;
}
''', encoding='utf-8')
            exe = root / 'drv'
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os',
                '-I', str(out_dir), str(drv), str(out_dir / 'cv0.c'), '-o', str(exe),
            ])
            subprocess.run([str(exe)], check=True, timeout=15)

    def test_sub_if_ge_and_pow2_mod_equivalence(self):
        def sub_if_ge(a, c):
            return {'op': 'ite', 'args': [{'op': 'ge', 'args': [a, c]}, {'op': 'sub', 'args': [a, c]}, a]}

        byte0 = {'op': 'bytes_at_or_zero', 'args': [{'event': 'pkt'}, 0]}
        mod8_chain = sub_if_ge(sub_if_ge(sub_if_ge(sub_if_ge(sub_if_ge(byte0, 128), 64), 32), 16), 8)
        raw_sub = sub_if_ge({'event': 'x'}, 100)
        model = {
            'ir_version': '0.6',
            'semantics': 'flat-efsm-atomic-ordered-v1',
            'protocol': 'sub-if-ge-test',
            'scope': {'terminal_states': [], 'excluded': ['none']},
            'states': ['S0'],
            'initial_state': 'S0',
            'requirements': {'REQ_S': {'source': 's.md#s', 'interpretation': 'sub_if_ge'}},
            'variables': {'r0': {'type': 'int', 'initial': 0}, 'r1': {'type': 'int', 'initial': 0}},
            'events': {'ev': {'origin': 'application', 'fields': {'pkt': 'bytes', 'x': 'int'}}},
            'messages': {'out': {'fields': {'a': 'int', 'b': 'int'}}},
            'timers': {},
            'transitions': [{
                'id': 'R0', 'from': 'S0', 'to': 'S0', 'event': 'ev', 'guard': True,
                'actions': [
                    {'set': {'var': 'r0', 'value': mod8_chain}},
                    {'set': {'var': 'r1', 'value': raw_sub}},
                    {'emit': {'message': 'out', 'fields': {'a': {'var': 'r0'}, 'b': {'var': 'r1'}}}},
                ],
                'requirements': ['REQ_S'],
            }],
            'invariants': [],
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mp = root / 'm.json'
            mp.write_text(json.dumps(model), encoding='utf-8')
            out_dir = root / 'gen'
            codegen_lib.generate_lib(mp, out_dir, prefix='sig0', byte_cap=32, arena_cap=512, fast_dispatch=True)
            c_src = (out_dir / 'sig0.c').read_text(encoding='utf-8')
            self.assertIn('& INT64_C(7)', c_src)
            self.assertIn('fsa_sub_if_ge(', c_src)
            drv = root / 'drv.c'
            drv.write_text('''
#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include "sig0.h"
static int64_t g_a = -1, g_b = -1;
static void on_out(void *ctx, int mid, const fsa_val_t *f, int nf) {
    (void)ctx; (void)mid; (void)nf;
    g_a = f[0].i64; g_b = f[1].i64;
}
int main(void) {
    sig0_machine_t m;
    assert(sig0_init(&m) == FSA_OK);
    const uint8_t b0[1] = {0xF5};
    const uint8_t b1[1] = {0x00};
    fsa_val_t args0[2] = { fsa_val_bytes(b0, 1), fsa_val_int(-5) };
    assert(sig0_step(&m, 1, SIG0_EV_EV, args0, 2, on_out, NULL, NULL) == FSA_OK);
    assert(g_a == (0xF5 & 7) && g_b == -5);
    fsa_val_t args1[2] = { fsa_val_bytes(b1, 1), fsa_val_int(100) };
    assert(sig0_step(&m, 2, SIG0_EV_EV, args1, 2, on_out, NULL, NULL) == FSA_OK);
    assert(g_a == 0 && g_b == 0);
    fsa_val_t args2[2] = { fsa_val_bytes(b0, 1), fsa_val_int(INT64_MIN) };
    assert(sig0_step(&m, 3, SIG0_EV_EV, args2, 2, on_out, NULL, NULL) == FSA_OK);
    assert(g_b == INT64_MIN);
    return 0;
}
''', encoding='utf-8')
            exe = root / 'drv'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-I', str(out_dir), str(drv), str(out_dir / 'sig0.c'), '-o', str(exe)])
            subprocess.run([str(exe)], check=True, timeout=15)

    def test_concat_len_zero_alloc_and_bytes_len_bounds(self):
        cat_bounded = {
            'op': 'bytes_concat',
            'args': [
                {'op': 'bytes_pack16be_mod', 'args': [{'event': 'hdr'}]},
                {'var': 'bv'},
            ],
        }
        cat_unbounded = {
            'op': 'bytes_concat',
            'args': [
                {'op': 'bytes_pack32be_mod', 'args': [{'event': 'hdr'}]},
                {'event': 'pay'},
            ],
        }
        model = {
            'ir_version': '0.6',
            'semantics': 'flat-efsm-atomic-ordered-v1',
            'protocol': 'concat-len-test',
            'scope': {'terminal_states': [], 'excluded': ['none']},
            'states': ['S0'],
            'initial_state': 'S0',
            'requirements': {'REQ_CL': {'source': 's.md#cl', 'interpretation': 'concat len'}},
            'variables': {
                'bv': {'type': 'bytes', 'initial': [1, 2, 3]},
                'n': {'type': 'int', 'initial': 0},
            },
            'events': {
                'bounded': {'origin': 'application', 'fields': {'hdr': 'int', 'pay': 'bytes'}},
                'unbounded': {'origin': 'application', 'fields': {'hdr': 'int', 'pay': 'bytes'}},
            },
            'messages': {'res': {'fields': {'v': 'int'}}},
            'timers': {},
            'transitions': [
                {
                    'id': 'BOUNDED', 'from': 'S0', 'to': 'S0', 'event': 'bounded', 'guard': True,
                    'actions': [
                        {'set': {'var': 'n', 'value': {'op': 'add', 'args': [{'op': 'bytes_len', 'args': [cat_bounded]}, {'op': 'bytes_len', 'args': [{'event': 'pay'}]}]}}},
                        {'emit': {'message': 'res', 'fields': {'v': {'var': 'n'}}}},
                    ],
                    'requirements': ['REQ_CL'],
                },
                {
                    'id': 'UNBOUNDED', 'from': 'S0', 'to': 'S0', 'event': 'unbounded', 'guard': True,
                    'actions': [
                        {'set': {'var': 'n', 'value': {'op': 'bytes_len', 'args': [cat_unbounded]}}},
                        {'emit': {'message': 'res', 'fields': {'v': {'var': 'n'}}}},
                    ],
                    'requirements': ['REQ_CL'],
                },
            ],
            'invariants': [],
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mp = root / 'm.json'
            mp.write_text(json.dumps(model), encoding='utf-8')
            out_dir = root / 'gen'
            codegen_lib.generate_lib(mp, out_dir, prefix='cl0', byte_cap=32, arena_cap=512, byte_var_caps={'bv': 8}, fast_dispatch=True)
            c_src = (out_dir / 'cl0.c').read_text(encoding='utf-8')
            # Bounded concat_len uses blen + 2 without allocating via cat/p16, and add uses '+' instead of fsa_rt_add
            self.assertIn('m->blen[0]', c_src)
            self.assertNotIn('fsa_rt_add(', c_src)
            # Unbounded concat_len folds to fsa_rt_len_cap without materializing fsa_rt_cat
            self.assertIn('fsa_rt_len_cap(', c_src)
            self.assertNotIn('fsa_rt_cat(', c_src)
            drv = root / 'drv.c'
            drv.write_text('''
#include <assert.h>
#include <string.h>
#include "cl0.h"
static int64_t g_v = -1;
static void on_out(void *ctx, int mid, const fsa_val_t *f, int nf) { (void)ctx; (void)mid; (void)nf; g_v = f[0].i64; }
int main(void) {
    cl0_machine_t m;
    assert(cl0_init(&m) == FSA_OK);
    const uint8_t p5[5] = {1,2,3,4,5};
    fsa_val_t a0[2] = { fsa_val_int(9), fsa_val_bytes(p5, 5) };
    assert(cl0_step(&m, 1, CL0_EV_BOUNDED, a0, 2, on_out, NULL, NULL) == FSA_OK);
    assert(g_v == (2 + 3) + 5);
    uint8_t p30[30]; memset(p30, 7, sizeof(p30));
    fsa_val_t a1[2] = { fsa_val_int(9), fsa_val_bytes(p30, 30) };
    assert(cl0_step(&m, 2, CL0_EV_UNBOUNDED, a1, 2, on_out, NULL, NULL) == -FSA_ERR_BYTE_CAP);
    return 0;
}
''', encoding='utf-8')
            exe = root / 'drv'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-I', str(out_dir), str(drv), str(out_dir / 'cl0.c'), '-o', str(exe)])
            subprocess.run([str(exe)], check=True, timeout=15)

    def test_expr_template_anti_unification_and_local_cse(self):
        def big_csum_expr(bv_name, tag_expr):
            return {
                'op': 'bytes_internet_checksum16',
                'args': [{
                    'op': 'bytes_concat',
                    'args': [
                        {'var': bv_name},
                        {'op': 'bytes_concat', 'args': [
                            {'bytes': [0, 58]},
                            {'op': 'bytes_concat', 'args': [
                                {'op': 'bytes_pack16be_mod', 'args': [{'op': 'add', 'args': [{'var': 'len_a'}, {'var': 'len_b'}]}]},
                                {'op': 'bytes_concat', 'args': [
                                    {'op': 'bytes_pack8_mod', 'args': [tag_expr]},
                                    {'op': 'bytes_concat', 'args': [
                                        {'op': 'bytes_slice', 'args': [{'event': 'pkt'}, 0, 16]},
                                        {'op': 'bytes_concat', 'args': [
                                            {'op': 'bytes_slice', 'args': [{'event': 'pkt'}, 16, 16]},
                                            {'op': 'bytes_concat', 'args': [
                                                {'op': 'bytes_pack32be_mod', 'args': [{'var': 'len_a'}]},
                                                {'op': 'bytes_pack32be_mod', 'args': [{'var': 'len_b'}]},
                                            ]},
                                        ]},
                                    ]},
                                ]},
                            ]},
                        ]},
                    ],
                }],
            }

        e0 = big_csum_expr('bv0', 135)
        e1 = big_csum_expr('bv1', {'event': 'sel'})
        # Repeat a strict subexpression twice inside an expr helper
        dup_sub = {'op': 'bytes_at_or_zero', 'args': [{'op': 'bytes_slice', 'args': [{'event': 'pkt'}, 4, 8]}, 2]}
        dup_expr0 = {'op': 'add', 'args': [dup_sub, {'op': 'add', 'args': [dup_sub, 1]}]}
        dup_expr1 = {'op': 'add', 'args': [dup_sub, {'op': 'add', 'args': [dup_sub, 2]}]}
        model = {
            'ir_version': '0.6',
            'semantics': 'flat-efsm-atomic-ordered-v1',
            'protocol': 'expr-tmpl-cse',
            'scope': {'terminal_states': [], 'excluded': ['none']},
            'states': ['S0'],
            'initial_state': 'S0',
            'requirements': {'REQ_ET': {'source': 's.md#et', 'interpretation': 'expr tmpl'}},
            'variables': {
                'bv0': {'type': 'bytes', 'initial': [1]*16},
                'bv1': {'type': 'bytes', 'initial': [2]*16},
                'len_a': {'type': 'int', 'initial': 8},
                'len_b': {'type': 'int', 'initial': 4},
                'out_c': {'type': 'int', 'initial': 0},
            },
            'events': {
                'e0': {'origin': 'application', 'fields': {'pkt': 'bytes', 'sel': 'int'}},
                'e1': {'origin': 'application', 'fields': {'pkt': 'bytes', 'sel': 'int'}},
            },
            'messages': {'m0': {'fields': {'c': 'int', 'd': 'int'}}},
            'timers': {},
            'transitions': [
                {
                    'id': 'T0', 'from': 'S0', 'to': 'S0', 'event': 'e0',
                    'guard': {'op': 'eq', 'args': [{'event': 'sel'}, 0]},
                    'actions': [
                        {'set': {'var': 'out_c', 'value': e0}},
                        {'emit': {'message': 'm0', 'fields': {'c': e0, 'd': dup_expr0}}},
                    ],
                    'requirements': ['REQ_ET'],
                },
                {
                    'id': 'T1', 'from': 'S0', 'to': 'S0', 'event': 'e0',
                    'guard': {'op': 'eq', 'args': [{'event': 'sel'}, 1]},
                    'actions': [
                        {'set': {'var': 'out_c', 'value': e1}},
                        {'emit': {'message': 'm0', 'fields': {'c': e1, 'd': dup_expr1}}},
                    ],
                    'requirements': ['REQ_ET'],
                },
            ],
            'invariants': [],
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mp = root / 'm.json'
            mp.write_text(json.dumps(model), encoding='utf-8')
            out_dir = root / 'gen'
            codegen_lib.generate_lib(mp, out_dir, prefix='etc0', byte_cap=128, arena_cap=1024, fast_dispatch=True)
            c_src = (out_dir / 'etc0.c').read_text(encoding='utf-8')
            self.assertIn('etc0_etmpl_0(', c_src)
            self.assertIn('etc0_tmpl_0(', c_src)
            self.assertIn('_tcse_0', c_src)
            self.assertNotIn('etc0_eval_ctx_t', c_src)
            self.assertNotIn('(cx)', c_src)
            self.assertEqual(c_src.count('fsa_rt_csumv('), 2)
            self.assertIn('etc0_expr_1(const etc0_machine_t *m, const fsa_rt_ctx_t *rt)', c_src)
            self.assertIn('etc0_expr_2(const fsa_val_t *ev, const fsa_rt_ctx_t *rt)', c_src)
            drv = root / 'drv.c'
            drv.write_text('''
#include <assert.h>
#include "etc0.h"
static int64_t g_c[2] = {-1, -1};
static void on_out(void *ctx, int mid, const fsa_val_t *f, int nf) { (void)ctx; (void)mid; (void)nf; g_c[0] = f[0].i64; g_c[1] = f[1].i64; }
int main(void) {
    etc0_machine_t m;
    assert(etc0_init(&m) == FSA_OK);
    uint8_t pkt[32]; for (int i = 0; i < 32; i++) pkt[i] = (uint8_t)(i + 1);
    fsa_val_t a0[2] = { fsa_val_bytes(pkt, 32), fsa_val_int(0) };
    assert(etc0_step(&m, 1, ETC0_EV_E0, a0, 2, on_out, NULL, NULL) == FSA_OK);
    assert(m.v[2] == g_c[0] && g_c[1] == (7 * 2 + 1));
    fsa_val_t a1[2] = { fsa_val_bytes(pkt, 32), fsa_val_int(1) };
    assert(etc0_step(&m, 2, ETC0_EV_E0, a1, 2, on_out, NULL, NULL) == FSA_OK);
    assert(m.v[2] == g_c[0] && g_c[0] != 0 && g_c[1] == (7 * 2 + 2));
    return 0;
}
''', encoding='utf-8')
            exe = root / 'drv'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', '-I', str(out_dir), str(drv), str(out_dir / 'etc0.c'), '-o', str(exe)])
            subprocess.run([str(exe)], check=True, timeout=15)


if __name__ == '__main__':
    unittest.main()
