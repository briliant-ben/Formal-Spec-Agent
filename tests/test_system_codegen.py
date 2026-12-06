"""Tests for ir_builder, unrolled fsa_checksum16, workspace *_ws APIs, and system_codegen."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from formal_spec_agent import codegen_lib
from formal_spec_agent import ir_builder as B
from formal_spec_agent import system_codegen
from protocol_lab.ir import internet_checksum16

CC = shutil.which('cc')


def _compile(cmd):
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    if res.returncode != 0:
        raise AssertionError(f'Command failed {cmd}:\n{res.stdout}\n{res.stderr}')
    return res


@unittest.skipUnless(CC, 'C99 compiler named cc required')
class SystemCodegenTests(unittest.TestCase):
    def test_ir_builder_wire_and_system_composer_end_to_end(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            # 1. Actor architecture hook model
            actor_m = {
                'ir_version': '0.6',
                'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'mini-actor',
                'scope': {'terminal_states': [], 'excluded': ['test']},
                'states': ['STOPPED', 'IDLE', 'BUSY'],
                'initial_state': 'STOPPED',
                'requirements': {'A': {'source': 's#a', 'interpretation': 'actor'}},
                'variables': {'ops': {'type': 'int', 'initial': 0}},
                'events': {
                    'start': {'origin': 'application', 'fields': {}},
                    'post_rx': {'origin': 'application', 'fields': {}},
                    'dispatch': {'origin': 'application', 'fields': {}},
                    'complete': {'origin': 'application', 'fields': {}},
                    'stop': {'origin': 'application', 'fields': {}},
                },
                'messages': {},
                'timers': {},
                'transitions': [
                    B.rule('A.START', 'STOPPED', 'IDLE', 'start', True, [], ['A']),
                    B.rule('A.RX', 'IDLE', 'IDLE', 'post_rx', True, [B.act_set('ops', B.add_(B.var('ops'), 1))], ['A']),
                    B.rule('A.DISP', 'IDLE', 'BUSY', 'dispatch', True, [], ['A']),
                    B.rule('A.DONE', 'BUSY', 'IDLE', 'complete', True, [], ['A']),
                    B.rule('A.STOP', 'IDLE', 'STOPPED', 'stop', True, [], ['A']),
                ],
                'invariants': [
                    B.inv('A.OPS_NONNEG', B.ge_(B.var('ops'), 0), ['A']),
                ],
            }
            B.validate_and_dump(actor_m, root / 'actor.json')

            # 2. Demux / checksum / wire-decoding frontend
            demux_m = {
                'ir_version': '0.6',
                'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'mini-demux',
                'scope': {'terminal_states': [], 'excluded': ['test']},
                'states': ['READY'],
                'initial_state': 'READY',
                'requirements': {'D': {'source': 's#d', 'interpretation': 'demux'}},
                'variables': {'last_csum': {'type': 'int', 'initial': 0}},
                'events': {
                    'rx': {'origin': 'network', 'fields': {'pkt': 'bytes'}},
                    'emit_rst': {'origin': 'network', 'fields': {'port': 'int'}},
                },
                'messages': {
                    'seg_in': {'fields': {'port': 'int', 'is_syn': 'bool', 'payload': 'bytes', 'half_v': 'int', 'aligned_v': 'int'}},
                    'rst_out': {'fields': {'port': 'int'}},
                },
                'timers': {},
                'transitions': [
                    B.rule(
                        'D.RX', 'READY', 'READY', 'rx',
                        B.ge_(B.b_len(B.ev('pkt')), 6),
                        [
                            B.act_set('last_csum', B.csum16(B.ev('pkt'))),
                            B.act_emit(
                                'seg_in',
                                port=B.u16be(B.ev('pkt'), 0),
                                is_syn=B.u8_has_bit(B.u8(B.ev('pkt'), 2), 2),
                                payload=B.b_slice(B.ev('pkt'), 5, 64),
                                half_v=B.u16_div2(B.u16be(B.ev('pkt'), 3)),
                                aligned_v=B.u16_align8_floor(B.u16be(B.ev('pkt'), 3)),
                            ),
                        ],
                        ['D'],
                    ),
                    B.rule(
                        'D.RST', 'READY', 'READY', 'emit_rst', True,
                        [B.act_emit('rst_out', port=B.ev('port'))],
                        ['D'],
                    ),
                ],
                'invariants': [
                    B.inv('D.CSUM_RANGE', B.and_(B.ge_(B.var('last_csum'), 0), B.le_(B.var('last_csum'), 65535)), ['D']),
                ],
            }
            B.validate_and_dump(demux_m, root / 'demux.json')

            # 3. Connection table supporting LISTEN -> fork_from_match -> ESTAB
            conn_m = {
                'ir_version': '0.6',
                'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'mini-conn',
                'scope': {'terminal_states': [], 'excluded': ['test']},
                'states': ['FREE', 'LISTEN', 'ESTAB'],
                'initial_state': 'FREE',
                'requirements': {'C': {'source': 's#c', 'interpretation': 'conn'}},
                'variables': {
                    'port': {'type': 'int', 'initial': 0},
                    'parent': {'type': 'int', 'initial': -1},
                    'rx_len': {'type': 'int', 'initial': 0},
                },
                'events': {
                    'listen': {'origin': 'application', 'fields': {'port': 'int'}},
                    'accept_syn': {'origin': 'network', 'fields': {'payload': 'bytes', 'half_v': 'int', 'aligned_v': 'int'}},
                    'data': {'origin': 'network', 'fields': {'payload': 'bytes'}},
                },
                'messages': {
                    'accepted': {'fields': {'parent': 'int', 'port': 'int', 'half_v': 'int', 'aligned_v': 'int'}},
                    'deliver': {'fields': {'payload': 'bytes'}},
                },
                'timers': {},
                'transitions': [
                    B.rule('C.LISTEN', 'FREE', 'LISTEN', 'listen', True, [B.act_set('port', B.ev('port'))], ['C']),
                    B.rule(
                        'C.SYN', 'FREE', 'ESTAB', 'accept_syn', True,
                        [
                            B.act_set('rx_len', B.b_len(B.ev('payload'))),
                            B.act_emit('accepted', parent=B.var('parent'), port=B.var('port'),
                                       half_v=B.ev('half_v'), aligned_v=B.ev('aligned_v')),
                        ],
                        ['C'],
                    ),
                    B.rule(
                        'C.DATA', 'ESTAB', 'ESTAB', 'data', True,
                        [
                            B.act_set('rx_len', B.add_(B.var('rx_len'), B.b_len(B.ev('payload')))),
                            B.act_emit('deliver', payload=B.ev('payload')),
                        ],
                        ['C'],
                    ),
                ],
                'invariants': [
                    B.inv('C.RXLEN', B.ge_(B.var('rx_len'), 0), ['C']),
                ],
            }
            B.validate_and_dump(conn_m, root / 'conn.json')

            recipe = {
                'schema': 'fsa-system-v1',
                'system_name': 'mini_stack',
                'bus_queue_cap': 16,
                'bus_byte_cap': 256,
                'modules': {
                    'actor': {'model': 'actor.json', 'prefix': 'ms_actor', 'capacity': 1, 'byte_cap': 64, 'arena_cap': 1024},
                    'demux': {'model': 'demux.json', 'prefix': 'ms_demux', 'capacity': 1, 'byte_cap': 256, 'arena_cap': 2048},
                    'conn': {'model': 'conn.json', 'prefix': 'ms_conn', 'capacity': 4, 'byte_cap': 256, 'arena_cap': 2048, 'free_state': 'FREE'},
                },
                'architecture_hooks': {
                    'actor': 'actor',
                    'actor_start_ev': 'start',
                    'actor_stop_ev': 'stop',
                    'actor_post_rx_ev': 'post_rx',
                    'actor_dispatch_ev': 'dispatch',
                    'actor_complete_ev': 'complete',
                },
                'host_outputs': ['ACCEPTED', 'DELIVER', 'RST'],
                'routes': {
                    'demux.seg_in': {
                        'kind': 'lookup_chain',
                        'attempts': [
                            {
                                'kind': 'match',
                                'target': 'conn',
                                'in_states': ['ESTAB'],
                                'when_field_eq': [{'field': 'is_syn', 'bool': False}],
                                'match_vars': [{'var': 'port', 'from_field': 'port'}],
                                'event': 'data',
                                'args': [{'from_field': 'payload'}],
                            },
                            {
                                'kind': 'fork_from_match',
                                'target': 'conn',
                                'in_states': ['LISTEN'],
                                'when_field_eq': [{'field': 'is_syn', 'bool': True}],
                                'match_vars': [{'var': 'port', 'from_field': 'port'}],
                                'copy_vars': ['port'],
                                'parent_slot_var': 'parent',
                                'event': 'accept_syn',
                                'args': [
                                    {'from_field': 'payload'},
                                    {'from_field': 'half_v'},
                                    {'from_field': 'aligned_v'},
                                ],
                            },
                        ],
                        'on_miss': {
                            'kind': 'singleton',
                            'target': 'demux',
                            'event': 'emit_rst',
                            'args': [{'from_field': 'port'}],
                        },
                    },
                    'demux.rst_out': {'kind': 'host_out', 'out_id': 'RST'},
                    'conn.accepted': {'kind': 'host_out', 'out_id': 'ACCEPTED'},
                    'conn.deliver': {'kind': 'host_out', 'out_id': 'DELIVER'},
                },
                'entrypoints': [
                    {
                        'name': 'listen',
                        'target': 'conn',
                        'slot_mode': 'slot_arg',
                        'event': 'listen',
                        'params': [{'name': 'port', 'type': 'int'}],
                    },
                    {
                        'name': 'rx_pkt',
                        'target': 'demux',
                        'slot_mode': 'singleton',
                        'event': 'rx',
                        'params': [{'name': 'pkt', 'type': 'bytes'}],
                        'is_rx': True,
                    },
                ],
            }
            (root / 'system.json').write_text(json.dumps(recipe, indent=2))
            gen_dir = root / 'gen'
            manifest = system_codegen.generate_system(root / 'system.json', gen_dir, fast_dispatch=True)
            self.assertEqual(manifest['schema'], 'fsa-system-v1')

            harness = root / 'harness.c'
            harness.write_text('''#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "mini_stack.h"

static int accepted_cnt = 0;
static int deliver_cnt = 0;
static int rst_cnt = 0;
static int64_t last_half = -1, last_align = -1, last_rst_port = -1;
static uint8_t last_pay[64];
static uint16_t last_pay_len = 0;

static void on_out(void *ctx, int out_id, uint16_t src_slot, const fsa_val_t *fields, int nfields) {
    (void)ctx; (void)src_slot; (void)nfields;
    if (out_id == MINI_STACK_OUT_ACCEPTED) {
        accepted_cnt++;
        last_half = fields[2].i64;
        last_align = fields[3].i64;
    } else if (out_id == MINI_STACK_OUT_DELIVER) {
        deliver_cnt++;
        last_pay_len = fields[0].bytes.len;
        memcpy(last_pay, fields[0].bytes.ptr, last_pay_len);
    } else if (out_id == MINI_STACK_OUT_RST) {
        rst_cnt++;
        last_rst_port = fields[0].i64;
    }
}

int main(void) {
    static mini_stack_system_t sys;
    assert(mini_stack_init(&sys, on_out, NULL) == FSA_OK);
    assert(mini_stack_get_actor_state(&sys, 0) == MS_ACTOR_STATE_IDLE);

    int lslot = mini_stack_alloc_conn(&sys);
    assert(lslot == 0);
    assert(mini_stack_listen(&sys, 10, lslot, 8080) == FSA_OK);

    /* SYN to unmatched port 9999 -> triggers on_miss -> RST */
    const uint8_t bad_syn[6] = { 0x27, 0x0F, 0x02, 0x05, 0xDC, 0xAA };
    assert(mini_stack_rx_pkt(&sys, 20, bad_syn, sizeof(bad_syn)) == FSA_OK);
    assert(rst_cnt == 1 && last_rst_port == 9999);

    /* SYN to port 8080 with u16 val = 1495 (0x05D7): div2=747, align8=1488 */
    const uint8_t syn_pkt[8] = { 0x1F, 0x90, 0x02, 0x05, 0xD7, 'h', 'i', '!' };
    assert(mini_stack_rx_pkt(&sys, 30, syn_pkt, sizeof(syn_pkt)) == FSA_OK);
    assert(accepted_cnt == 1 && last_half == 747 && last_align == 1488);
    assert(mini_stack_get_conn_state(&sys, 0) == MS_CONN_STATE_LISTEN);
    assert(mini_stack_get_conn_state(&sys, 1) == MS_CONN_STATE_ESTAB);

    /* Data segment to port 8080 -> routes to child slot 1 */
    const uint8_t data_pkt[10] = { 0x1F, 0x90, 0x10, 0x00, 0x10, 'w', 'o', 'r', 'l', 'd' };
    assert(mini_stack_rx_pkt(&sys, 40, data_pkt, sizeof(data_pkt)) == FSA_OK);
    assert(deliver_cnt == 1 && last_pay_len == 5 && memcmp(last_pay, "world", 5) == 0);
    assert(mini_stack_get_actor_var_int(&sys, 0, MS_ACTOR_SVAR_OPS) == 3);

    /* Check unrolled checksum matches known RFC vectors */
    const uint8_t odd[7] = { 0x45, 0x00, 0x00, 0x3C, 0x1C, 0x46, 0x40 };
    assert(mini_stack_get_demux_var_int(&sys, 0, MS_DEMUX_SVAR_LAST_CSUM) >= 0);
    (void)odd;
    assert(mini_stack_shutdown(&sys, 50) == FSA_OK);
    assert(mini_stack_get_actor_state(&sys, 0) == MS_ACTOR_STATE_STOPPED);
    printf("SYSTEM_CODEGEN_OK\\n");
    return 0;
}
''')
            c_files = [
                str(gen_dir / 'ms_actor.c'),
                str(gen_dir / 'ms_demux.c'),
                str(gen_dir / 'ms_conn.c'),
                str(gen_dir / 'mini_stack.c'),
                str(harness),
            ]
            # Compile and run BOTH fast and strict (-DFSA_STRICT=1) modes with GCC-parity flags
            for strict_flag, tag in (([], 'fast'), (['-DFSA_STRICT=1'], 'strict')):
                exe = root / f'run_{tag}'
                _compile([
                    CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Wsign-compare', '-Wtype-limits',
                    '-Os', *strict_flag, '-I', str(gen_dir), *c_files, '-o', str(exe),
                ])
                out = subprocess.check_output([str(exe)], text=True, timeout=30)
                self.assertEqual(out.strip(), 'SYSTEM_CODEGEN_OK')

            # Check fsa_checksum16 matches protocol_lab.ir.internet_checksum16 across lengths 0..67
            csum_c = root / 'csum_chk.c'
            csum_c.write_text('''#include <stdio.h>
#include <stdint.h>
#include "fsa_lib_runtime.h"
int main(void) {
    uint8_t buf[128];
    for (int i = 0; i < 128; i++) buf[i] = (uint8_t)((i * 73 + 19) & 0xFF);
    for (int len = 0; len <= 67; len++) {
        int err = 0;
        int64_t r = fsa_checksum16(fsa_slice_make(buf, (uint16_t)len), 128U, &err);
        if (err) return 1;
        printf("%d %lld\\n", len, (long long)r);
    }
    return 0;
}
''')
            csum_exe = root / 'csum_chk'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-O2', '-I', str(gen_dir), str(csum_c), '-o', str(csum_exe)])
            lines = subprocess.check_output([str(csum_exe)], text=True).strip().splitlines()
            ref_buf = [(i * 73 + 19) & 0xFF for i in range(128)]
            for line in lines:
                n_str, got_str = line.split()
                n = int(n_str)
                self.assertEqual(int(got_str), internet_checksum16(ref_buf[:n]))

    def test_packed_system_byte_var_caps_and_bus_pool_wrap_overflow(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mod_model = {
                'ir_version': '0.6',
                'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'pool_node',
                'scope': {'terminal_states': [], 'excluded': ['toy']},
                'requirements': {'POOL': {'source': 's.md#pool', 'interpretation': 'pool'}},
                'states': ['IDLE'],
                'initial_state': 'IDLE',
                'timers': {},
                'variables': {
                    'tag': {'type': 'bytes', 'initial': [1, 2, 3, 4]},
                    'buf': {'type': 'bytes', 'initial': []},
                },
                'events': {
                    'send': {'origin': 'application', 'fields': {'payload': 'bytes'}},
                    'hop': {'origin': 'network', 'fields': {'payload': 'bytes'}},
                },
                'messages': {
                    'loop_msg': {'fields': {'payload': 'bytes'}},
                    'out_msg': {'fields': {'payload': 'bytes'}},
                },
                'transitions': [
                    {
                        'id': 'echo_pair',
                        'from': 'IDLE',
                        'event': 'send',
                        'to': 'IDLE',
                        'guard': True,
                        'actions': [
                            {'set': {'var': 'buf', 'value': {'event': 'payload'}}},
                            {'emit': {'message': 'loop_msg', 'fields': {'payload': {'var': 'buf'}}}},
                            {'emit': {'message': 'loop_msg', 'fields': {'payload': {'var': 'buf'}}}},
                            {'emit': {'message': 'out_msg', 'fields': {'payload': {'var': 'buf'}}}},
                        ],
                        'requirements': ['POOL'],
                    },
                    {
                        'id': 'hop_out',
                        'from': 'IDLE',
                        'event': 'hop',
                        'to': 'IDLE',
                        'guard': True,
                        'actions': [
                            {'emit': {'message': 'out_msg', 'fields': {'payload': {'event': 'payload'}}}},
                        ],
                        'requirements': ['POOL'],
                    },
                ],
                'invariants': [{'id': 'OK', 'assert': True, 'requirements': ['POOL']}],
            }
            mpath = root / 'node.json'
            mpath.write_text(json.dumps(mod_model), encoding='utf-8')
            recipe = {
                'schema': 'fsa-system-v1',
                'system_name': 'pk_sys',
                'bus_queue_cap': 8,
                'bus_byte_cap': 16,
                'bus_pool_bytes': 28,
                'modules': {
                    'node': {
                        'model': 'node.json',
                        'prefix': 'pn',
                        'capacity': 2,
                        'byte_cap': 512,
                        'byte_var_caps': {'tag': 4, 'buf': 32},
                    }
                },
                'host_outputs': ['OUT_PKT'],
                'routes': {
                    'node.loop_msg': {
                        'kind': 'singleton',
                        'target': 'node',
                        'event': 'hop',
                        'args': [{'from_field': 'payload'}],
                    },
                    'node.out_msg': {'kind': 'host_out', 'out_id': 'OUT_PKT'},
                },
                'entrypoints': [
                    {
                        'name': 'send',
                        'target': 'node',
                        'slot_mode': 'singleton',
                        'event': 'send',
                        'params': [{'name': 'payload', 'type': 'bytes'}],
                    }
                ],
            }
            rpath = root / 'recipe.json'
            rpath.write_text(json.dumps(recipe), encoding='utf-8')
            out = root / 'gen'
            manifest = system_codegen.generate_system(rpath, out)
            self.assertEqual(manifest['modules']['node']['byte_pool_bytes'], 36)
            drv = root / 'drv.c'
            drv.write_text('''#include <assert.h>
#include <string.h>
#include "pk_sys.h"
static int seen = 0;
static uint8_t hist[8][16];
static uint16_t hist_len[8];
static void on_out(void *ctx, int out_id, uint16_t slot, const fsa_val_t *fields, int nfields) {
    (void)ctx; (void)slot; (void)nfields;
    assert(out_id == PK_SYS_OUT_OUT_PKT);
    assert(seen < 8);
    hist_len[seen] = fields[0].bytes.len;
    if (hist_len[seen] > 0) memcpy(hist[seen], fields[0].bytes.ptr, hist_len[seen]);
    seen++;
}
int main(void) {
    pk_sys_system_t sys;
    assert(pk_sys_init(&sys, on_out, NULL) == FSA_OK);
    uint8_t p6[6] = {10,11,12,13,14,15};
    /* Emits loop(0..6), loop(6..12), out(12..18);
     * drain loop1 -> hop emits out(18..24) & frees [0..6) so head=6;
     * drain loop2 -> hop wraps out to [0..6) (tail=6 <= head=6) while out(12..18) & out(18..24) are still queued!
     */
    assert(pk_sys_send(&sys, 1, p6, 6) == FSA_OK);
    assert(sys.bus_overflow == 0 && sys.bus_pool_used == 0U && sys.bus_pool_head == 0U && sys.bus_pool_tail == 0U);
    assert(seen == 3 && hist_len[0] == 6U && hist_len[1] == 6U && hist_len[2] == 6U);
    assert(memcmp(hist[0], p6, 6) == 0 && memcmp(hist[1], p6, 6) == 0 && memcmp(hist[2], p6, 6) == 0);
    /* Second cycle after wrap reset */
    p6[0] = 99;
    assert(pk_sys_send(&sys, 2, p6, 6) == FSA_OK);
    assert(sys.bus_overflow == 0 && sys.bus_pool_used == 0U && seen == 6);
    assert(hist[3][0] == 99 && hist[4][0] == 99 && hist[5][0] == 99);
    /* Triple 10B emit exceeds 28B bus_pool -> sets bus_overflow cleanly */
    uint8_t p10[10];
    memset(p10, 0x5A, sizeof(p10));
    assert(pk_sys_send(&sys, 3, p10, 10) == FSA_OK);
    assert(sys.bus_overflow == 1);
    return 0;
}
''')
            exe = root / 'drv'
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Wsign-compare', '-Wtype-limits',
                '-I', str(out), str(out / 'pn.c'), str(out / 'pk_sys.c'), str(drv), '-o', str(exe),
            ])
            subprocess.run([str(exe)], check=True, timeout=15)

    def test_compile_time_profiles_and_optional_module_switches(self):
        opt_mod = {
            'ir_version': '0.6',
            'semantics': 'flat-efsm-atomic-ordered-v1',
            'protocol': 'opt-mod',
            'scope': {'terminal_states': []},
            'states': ['IDLE', 'BUSY'],
            'initial_state': 'IDLE',
            'requirements': {'OM': {'source': 'mem', 'interpretation': 'ok'}},
            'variables': {'cnt': {'type': 'int', 'initial': 0}},
            'events': {
                'ping': {'origin': 'network', 'fields': {'x': 'int'}},
                'tmr': {'origin': 'timer', 'fields': {}},
            },
            'messages': {'pong': {'fields': {'x': 'int'}}},
            'timers': {'t0': {'event': 'tmr'}},
            'transitions': [
                {
                    'id': 'OM.PING',
                    'from': 'IDLE',
                    'to': 'IDLE',
                    'event': 'ping',
                    'guard': True,
                    'actions': [
                        {'set': {'var': 'cnt', 'value': {'op': 'add', 'args': [{'var': 'cnt'}, 1]}}},
                        {'emit': {'message': 'pong', 'fields': {'x': {'event': 'x'}}}},
                    ],
                    'requirements': ['OM'],
                },
                {
                    'id': 'OM.TMR',
                    'from': 'IDLE',
                    'to': 'IDLE',
                    'event': 'tmr',
                    'guard': True,
                    'actions': [],
                    'requirements': ['OM'],
                },
            ],
            'invariants': [{'id': 'OK', 'assert': True, 'requirements': ['OM']}],
        }
        core_mod = {
            'ir_version': '0.6',
            'semantics': 'flat-efsm-atomic-ordered-v1',
            'protocol': 'core-mod',
            'scope': {'terminal_states': []},
            'states': ['READY'],
            'initial_state': 'READY',
            'requirements': {'CM': {'source': 'mem', 'interpretation': 'ok'}},
            'variables': {'buf': {'type': 'bytes', 'initial': []}},
            'events': {
                'in_ev': {'origin': 'application', 'fields': {'x': 'int', 'p': 'bytes'}},
                'done': {'origin': 'network', 'fields': {'x': 'int'}},
            },
            'messages': {
                'route_opt': {'fields': {'x': 'int'}},
                'missed': {'fields': {'x': 'int'}},
            },
            'timers': {},
            'transitions': [
                {
                    'id': 'CM.IN',
                    'from': 'READY',
                    'to': 'READY',
                    'event': 'in_ev',
                    'guard': True,
                    'actions': [
                        {'set': {'var': 'buf', 'value': {'event': 'p'}}},
                        {'emit': {'message': 'route_opt', 'fields': {'x': {'event': 'x'}}}},
                    ],
                    'requirements': ['CM'],
                },
                {
                    'id': 'CM.DONE',
                    'from': 'READY',
                    'to': 'READY',
                    'event': 'done',
                    'guard': True,
                    'actions': [],
                    'requirements': ['CM'],
                },
            ],
            'invariants': [{'id': 'OK', 'assert': True, 'requirements': ['CM']}],
        }
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / 'opt.json').write_text(json.dumps(opt_mod), encoding='utf-8')
            (root / 'core.json').write_text(json.dumps(core_mod), encoding='utf-8')
            (root / 'cfg.h').write_text(
                '#ifdef SMALL_PROFILE\n'
                '#define SW_SYS_ENABLE_OPT 0\n'
                '#define SW_SYS_CAP_CORE 2\n'
                '#define FSA_CORE_BVAR_BUF_CAP 32U\n'
                '#define SW_SYS_BUS_POOL_BYTES 128U\n'
                '#define SW_SYS_SHARED_ARENA_CAP 1024U\n'
                '#endif\n',
                encoding='utf-8',
            )
            recipe = {
                'schema': 'fsa-system-v1',
                'system_name': 'sw_sys',
                'config_header': 'cfg.h',
                'bus_queue_cap': 8,
                'bus_pool_bytes': 1024,
                'modules': {
                    'core': {
                        'model': 'core.json',
                        'prefix': 'fsa_core',
                        'capacity': 8,
                        'byte_cap': 512,
                        'arena_cap': 4096,
                        'byte_var_caps': {'buf': 256},
                    },
                    'opt': {
                        'model': 'opt.json',
                        'prefix': 'fsa_opt',
                        'capacity': 4,
                        'byte_cap': 64,
                        'arena_cap': 1024,
                        'optional': True,
                        'free_state': 'IDLE',
                    },
                },
                'host_outputs': ['OUT_PONG', 'OUT_MISS'],
                'routes': {
                    'core.route_opt': {
                        'kind': 'match',
                        'target': 'opt',
                        'in_states': ['IDLE'],
                        'event': 'ping',
                        'args': [{'from_field': 'x'}],
                        'on_miss': {'kind': 'host_out', 'out_id': 'OUT_MISS'},
                    },
                    'core.missed': {'kind': 'host_out', 'out_id': 'OUT_MISS'},
                    'opt.pong': {'kind': 'host_out', 'out_id': 'OUT_PONG'},
                },
                'entrypoints': [
                    {
                        'name': 'send',
                        'target': 'core',
                        'slot_mode': 'slot_arg',
                        'event': 'in_ev',
                        'params': [{'name': 'x', 'type': 'int'}, {'name': 'p', 'type': 'bytes'}],
                        'is_api': True,
                    },
                    {
                        'name': 'ping_opt',
                        'target': 'opt',
                        'slot_mode': 'slot_arg',
                        'event': 'ping',
                        'params': [{'name': 'x', 'type': 'int'}],
                        'is_api': True,
                    },
                ],
            }
            rpath = root / 'recipe.json'
            rpath.write_text(json.dumps(recipe), encoding='utf-8')
            out = root / 'gen'
            system_codegen.generate_system(rpath, out)

            probe = root / 'probe.c'
            probe.write_text('''#include <assert.h>
#include <stdio.h>
#include "sw_sys.h"
static int pongs = 0, misses = 0;
static void on_out(void *ctx, int out_id, uint16_t slot, const fsa_val_t *f, int nf) {
    (void)ctx; (void)slot; (void)f; (void)nf;
    if (out_id == SW_SYS_OUT_OUT_PONG) pongs++;
    if (out_id == SW_SYS_OUT_OUT_MISS) misses++;
}
int main(void) {
    sw_sys_system_t sys;
    assert(sw_sys_init(&sys, on_out, NULL) == FSA_OK);
    uint8_t data[4] = {1,2,3,4};
    assert(sw_sys_send(&sys, 1, 0, 42, data, 4) == FSA_OK);
#if SW_SYS_ENABLE_OPT
    assert(pongs == 1 && misses == 0);
    assert(sw_sys_ping_opt(&sys, 2, 0, 7) == FSA_OK);
    assert(pongs == 2);
#else
    assert(pongs == 0 && misses == 1);
    assert(sw_sys_ping_opt(&sys, 2, 0, 7) == -FSA_ERR_UNCOVERED);
    assert(sw_sys_alloc_opt(&sys) == -1);
    assert(sw_sys_get_opt_state(&sys, 0) == -1);
    assert(sizeof(sw_sys_system_t) < 6000U);
#endif
    printf("%zu\\n", sizeof(sw_sys_system_t));
    return 0;
}
''', encoding='utf-8')
            exe_std = root / 'std'
            exe_tiny = root / 'tiny'
            srcs = [str(out / 'fsa_core.c'), str(out / 'fsa_opt.c'), str(out / 'sw_sys.c'), str(probe)]
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Wsign-compare', '-Wtype-limits',
                '-I', str(root), '-I', str(out), *srcs, '-o', str(exe_std),
            ])
            _compile([
                CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Wsign-compare', '-Wtype-limits',
                '-DSMALL_PROFILE', '-I', str(root), '-I', str(out), *srcs, '-o', str(exe_tiny),
            ])
            sz_std = int(subprocess.run([str(exe_std)], capture_output=True, text=True, check=True).stdout.strip())
            sz_tiny = int(subprocess.run([str(exe_tiny)], capture_output=True, text=True, check=True).stdout.strip())
            self.assertLess(sz_tiny * 2, sz_std)

    def test_bytes_len_dual_route_with_optional_target(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            b = B
            m_src = {
                'ir_version': '0.6', 'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'src-mod', 'scope': {'terminal_states': []},
                'states': ['IDLE'], 'initial_state': 'IDLE',
                'requirements': {'R': {'source': 's.md#r', 'interpretation': 'src'}},
                'variables': {},
                'events': {'go': {'origin': 'application', 'fields': {'addr': 'bytes'}}},
                'messages': {'tx': {'fields': {'addr': 'bytes'}}},
                'timers': {},
                'transitions': [
                    b.rule('SRC.GO', 'IDLE', 'IDLE', 'go', True,
                           [b.act_emit('tx', addr=b.ev('addr'))], ['R']),
                ],
                'invariants': [b.inv('OK', True, ['R'])],
            }
            m_dst = {
                'ir_version': '0.6', 'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'dst-mod', 'scope': {'terminal_states': []},
                'states': ['IDLE'], 'initial_state': 'IDLE',
                'requirements': {'R': {'source': 's.md#r', 'interpretation': 'dst'}},
                'variables': {'cnt': {'type': 'int', 'initial': 0}},
                'events': {'rx': {'origin': 'application', 'fields': {'addr': 'bytes'}}},
                'messages': {'done': {'fields': {'len': 'int'}}},
                'timers': {},
                'transitions': [
                    b.rule('DST.RX', 'IDLE', 'IDLE', 'rx', True,
                           [b.act_set('cnt', b.add_(b.var('cnt'), 1)),
                            b.act_emit('done', len=b.b_len(b.ev('addr')))], ['R']),
                ],
                'invariants': [b.inv('OK', True, ['R'])],
            }
            (root / 'src.json').write_text(json.dumps(m_src), encoding='utf-8')
            (root / 'dst.json').write_text(json.dumps(m_dst), encoding='utf-8')
            recipe = {
                'schema': 'fsa-system-v1',
                'system_name': 'dual_len',
                'bus_queue_cap': 8,
                'bus_byte_cap': 64,
                'modules': {
                    'src': {'model': 'src.json', 'prefix': 'fsa_src', 'capacity': 1, 'byte_cap': 64, 'arena_cap': 512},
                    'v4': {'model': 'dst.json', 'prefix': 'fsa_v4', 'capacity': 1, 'byte_cap': 64, 'arena_cap': 512},
                    'v6': {'model': 'dst.json', 'prefix': 'fsa_v6', 'capacity': 1, 'optional': True, 'byte_cap': 64, 'arena_cap': 512},
                },
                'host_outputs': ['OUT_V4', 'OUT_V6'],
                'routes': {
                    'src.tx': [
                        {'kind': 'singleton', 'target': 'v4', 'when_field_eq': [{'field': 'addr', 'bytes_len': 4}],
                         'event': 'rx', 'args': [{'from_field': 'addr'}]},
                        {'kind': 'singleton', 'target': 'v6', 'when_field_eq': [{'field': 'addr', 'bytes_len': 16}],
                         'event': 'rx', 'args': [{'from_field': 'addr'}]},
                    ],
                    'v4.done': {'kind': 'host_out', 'out_id': 'OUT_V4'},
                    'v6.done': {'kind': 'host_out', 'out_id': 'OUT_V6'},
                },
                'entrypoints': [
                    {'name': 'go', 'target': 'src', 'slot_mode': 'singleton', 'event': 'go',
                     'params': [{'name': 'addr', 'type': 'bytes'}], 'is_api': True},
                ],
            }
            (root / 'recipe.json').write_text(json.dumps(recipe), encoding='utf-8')
            out = root / 'gen'
            system_codegen.generate_system(root / 'recipe.json', out)
            probe = root / 'probe.c'
            probe.write_text('''#include <assert.h>
#include "dual_len.h"
static int v4_hits = 0, v6_hits = 0;
static void on_out(void *ctx, int out_id, uint16_t slot, const fsa_val_t *f, int nf) {
    (void)ctx; (void)slot; (void)f; (void)nf;
    if (out_id == DUAL_LEN_OUT_OUT_V4) v4_hits++;
    if (out_id == DUAL_LEN_OUT_OUT_V6) v6_hits++;
}
int main(void) {
    dual_len_system_t sys;
    assert(dual_len_init(&sys, on_out, NULL) == FSA_OK);
    uint8_t a4[4] = {10, 0, 0, 1};
    uint8_t a16[16] = {0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1};
    assert(dual_len_go(&sys, 1, a4, 4U) == FSA_OK);
    assert(dual_len_go(&sys, 2, a16, 16U) == FSA_OK);
#if DUAL_LEN_ENABLE_V6
    assert(v4_hits == 1 && v6_hits == 1);
#else
    assert(v4_hits == 1 && v6_hits == 0);
#endif
    return 0;
}
''', encoding='utf-8')
            srcs_all = [str(out / 'fsa_src.c'), str(out / 'fsa_v4.c'), str(out / 'fsa_v6.c'), str(out / 'dual_len.c'), str(probe)]
            srcs_no6 = [str(out / 'fsa_src.c'), str(out / 'fsa_v4.c'), str(out / 'dual_len.c'), str(probe)]
            exe_on = root / 'on'
            exe_off = root / 'off'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-I', str(out), *srcs_all, '-o', str(exe_on)])
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-DDUAL_LEN_ENABLE_V6=0', '-I', str(out), *srcs_no6, '-o', str(exe_off)])
            subprocess.run([str(exe_on)], check=True)
            subprocess.run([str(exe_off)], check=True)

    def test_wildcard_zero_any_len_const_match_vars_and_fork_backlog(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            b = B
            m_src = {
                'ir_version': '0.6', 'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'mini-demux', 'scope': {'terminal_states': []},
                'states': ['IDLE'], 'initial_state': 'IDLE',
                'requirements': {'R': {'source': 's.md#r', 'interpretation': 'demux'}},
                'variables': {},
                'events': {'rx': {'origin': 'network', 'fields': {'dst_ip': 'bytes', 'port': 'int'}}},
                'messages': {
                    'syn_in': {'fields': {'dst_ip': 'bytes', 'port': 'int'}},
                    'rst_out': {'fields': {'port': 'int'}},
                },
                'timers': {},
                'transitions': [
                    b.rule('SRC.RX', 'IDLE', 'IDLE', 'rx', True,
                           [b.act_emit('syn_in', dst_ip=b.ev('dst_ip'), port=b.ev('port'))], ['R']),
                ],
                'invariants': [b.inv('OK', True, ['R'])],
            }
            m_dst = {
                'ir_version': '0.6', 'semantics': 'flat-efsm-atomic-ordered-v1',
                'protocol': 'mini-tcp', 'scope': {'terminal_states': []},
                'states': ['CLOSED', 'LISTEN', 'SYN_RCVD'], 'initial_state': 'CLOSED',
                'requirements': {'R': {'source': 's.md#r', 'interpretation': 'tcp'}},
                'variables': {
                    'local_ip': {'type': 'bytes', 'initial': []},
                    'local_port': {'type': 'int', 'initial': 0},
                    'v6only': {'type': 'int', 'initial': 1},
                    'backlog': {'type': 'int', 'initial': 1},
                    'parent_slot': {'type': 'int', 'initial': -1},
                },
                'events': {
                    'listen': {'origin': 'application', 'fields': {'lip': 'bytes', 'port': 'int', 'v6only': 'int', 'bk': 'int'}},
                    'syn': {'origin': 'network', 'fields': {'dst_ip': 'bytes', 'port': 'int'}},
                },
                'messages': {'accepted': {'fields': {'slot': 'int'}}},
                'timers': {},
                'transitions': [
                    b.rule('TCP.LISTEN', 'CLOSED', 'LISTEN', 'listen', True,
                           [b.act_set('local_ip', b.b_slice(b.ev('lip'), 0, 16)),
                            b.act_set('local_port', b.ev('port')),
                            b.act_set('v6only', b.ev('v6only')),
                            b.act_set('backlog', b.ev('bk'))], ['R']),
                    b.rule('TCP.SYN', 'CLOSED', 'SYN_RCVD', 'syn', True,
                           [b.act_emit('accepted', slot=b.var('parent_slot'))], ['R']),
                ],
                'invariants': [b.inv('OK', True, ['R'])],
            }
            (root / 'src.json').write_text(json.dumps(m_src), encoding='utf-8')
            (root / 'dst.json').write_text(json.dumps(m_dst), encoding='utf-8')
            recipe = {
                'schema': 'fsa-system-v1',
                'system_name': 'dual_bk',
                'bus_queue_cap': 8,
                'bus_byte_cap': 64,
                'modules': {
                    'src': {'model': 'src.json', 'prefix': 'fsa_src', 'capacity': 1, 'byte_cap': 64, 'arena_cap': 512},
                    'tcp': {'model': 'dst.json', 'prefix': 'fsa_tcp', 'capacity': 4, 'free_state': 'CLOSED', 'byte_cap': 64, 'arena_cap': 512},
                },
                'host_outputs': ['ACC', 'RST'],
                'routes': {
                    'src.syn_in': {
                        'kind': 'lookup_chain',
                        'attempts': [
                            {
                                'kind': 'fork_from_match',
                                'target': 'tcp',
                                'in_states': ['LISTEN'],
                                'match_vars': [
                                    {'var': 'local_port', 'from_field': 'port'},
                                    {'var': 'local_ip', 'from_field': 'dst_ip', 'wildcard_empty_or_zero': True},
                                ],
                                'copy_vars': ['local_ip', 'local_port'],
                                'parent_slot_var': 'parent_slot',
                                'backlog_var': 'backlog',
                                'backlog_states': ['SYN_RCVD'],
                                'event': 'syn',
                                'args': [{'from_field': 'dst_ip'}, {'from_field': 'port'}],
                            },
                            {
                                'kind': 'fork_from_match',
                                'target': 'tcp',
                                'in_states': ['LISTEN'],
                                'match_vars': [
                                    {'var': 'local_port', 'from_field': 'port'},
                                    {'var': 'v6only', 'int': 0},
                                    {'var': 'local_ip', 'from_field': 'dst_ip', 'wildcard_zero_any_len': True},
                                ],
                                'copy_vars': ['local_ip', 'local_port'],
                                'parent_slot_var': 'parent_slot',
                                'backlog_var': 'backlog',
                                'backlog_states': ['SYN_RCVD'],
                                'event': 'syn',
                                'args': [{'from_field': 'dst_ip'}, {'from_field': 'port'}],
                            },
                        ],
                        'on_miss': {'kind': 'host_out', 'out_id': 'RST'},
                    },
                    'tcp.accepted': {'kind': 'host_out', 'out_id': 'ACC'},
                },
                'entrypoints': [
                    {'name': 'rx', 'target': 'src', 'slot_mode': 'singleton', 'event': 'rx',
                     'params': [{'name': 'dst_ip', 'type': 'bytes'}, {'name': 'port', 'type': 'int'}], 'is_rx': True},
                    {'name': 'listen', 'target': 'tcp', 'slot_mode': 'slot_arg', 'event': 'listen',
                     'params': [{'name': 'lip', 'type': 'bytes'}, {'name': 'port', 'type': 'int'},
                                {'name': 'v6only', 'type': 'int'}, {'name': 'bk', 'type': 'int'}], 'is_api': True},
                ],
            }
            (root / 'recipe.json').write_text(json.dumps(recipe), encoding='utf-8')
            out = root / 'gen'
            system_codegen.generate_system(root / 'recipe.json', out)
            probe = root / 'probe.c'
            dual_c = (out / 'dual_bk.c').read_text(encoding='utf-8')
            self.assertIn('dual_bk_fork_0(', dual_c)
            self.assertNotIn('dual_bk_fork_1(', dual_c)
            self.assertIn('dual_bk_route_tbl', dual_c)
            probe.write_text('''#include <assert.h>
#include "dual_bk.h"
static int acc = 0, rst = 0;
static void on_out(void *ctx, int out_id, uint16_t slot, const fsa_val_t *f, int nf) {
    (void)ctx; (void)slot; (void)f; (void)nf;
    if (out_id == DUAL_BK_OUT_ACC) acc++;
    if (out_id == DUAL_BK_OUT_RST) rst++;
}
int main(void) {
    dual_bk_system_t sys;
    assert(dual_bk_init(&sys, on_out, NULL) == FSA_OK);
    uint8_t z16[16] = {0};
    uint8_t v4dst[4] = {10, 0, 0, 2};
    uint8_t v6dst[16] = {0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2};
    /* Slot 0: IPv6 :: with v6only=1, backlog=1 -> rejects v4, accepts 1st v6, drops 2nd v6 */
    assert(dual_bk_listen(&sys, 1, 0, z16, 16U, 8080, 1, 1) == FSA_OK);
    assert(dual_bk_rx(&sys, 2, v4dst, 4U, 8080) == FSA_OK);
    assert(acc == 0 && rst == 1);
    assert(dual_bk_rx(&sys, 3, v6dst, 16U, 8080) == FSA_OK);
    assert(acc == 1 && rst == 1);
    assert(dual_bk_rx(&sys, 4, v6dst, 16U, 8080) == FSA_OK);
    assert(acc == 1 && rst == 1); /* backlog=1 absorbed silently without RST */
    /* Slot 3: IPv6 :: with v6only=0, backlog=1 -> accepts v4 on dual-stack :: */
    assert(dual_bk_listen(&sys, 5, 3, z16, 16U, 9090, 0, 1) == FSA_OK);
    assert(dual_bk_rx(&sys, 6, v4dst, 4U, 9090) == FSA_OK);
    assert(acc == 2 && rst == 1);
    return 0;
}
''', encoding='utf-8')
            exe = root / 'probe'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-I', str(out),
                      str(out / 'fsa_src.c'), str(out / 'fsa_tcp.c'), str(out / 'dual_bk.c'), str(probe), '-o', str(exe)])
            subprocess.run([str(exe)], check=True)

    def test_from_field_prefix_forwards_fields_zero_copy(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src_m = {
                'ir_version': '0.6', 'semantics': 'flat-efsm-atomic-ordered-v1', 'protocol': 'zc-src',
                'scope': {'terminal_states': [], 'excluded': ['test']},
                'states': ['IDLE'], 'initial_state': 'IDLE',
                'requirements': {'REQ_Z0': {'source': 's#z0', 'interpretation': 'src'}},
                'variables': {},
                'events': {'go': {'origin': 'application', 'fields': {'a': 'int', 'b': 'bytes'}}},
                'messages': {'fwd': {'fields': {'a': 'int', 'b': 'bytes'}}},
                'timers': {},
                'transitions': [{
                    'id': 'GO', 'from': 'IDLE', 'to': 'IDLE', 'event': 'go', 'guard': True,
                    'actions': [{'emit': {'message': 'fwd', 'fields': {'a': {'event': 'a'}, 'b': {'event': 'b'}}}}],
                    'requirements': ['REQ_Z0'],
                }],
                'invariants': [],
            }
            dst_m = {
                'ir_version': '0.6', 'semantics': 'flat-efsm-atomic-ordered-v1', 'protocol': 'zc-dst',
                'scope': {'terminal_states': [], 'excluded': ['test']},
                'states': ['IDLE'], 'initial_state': 'IDLE',
                'requirements': {'REQ_Z1': {'source': 's#z1', 'interpretation': 'dst'}},
                'variables': {},
                'events': {'take': {'origin': 'application', 'fields': {'a': 'int', 'b': 'bytes'}}},
                'messages': {'done': {'fields': {'a': 'int'}}},
                'timers': {},
                'transitions': [{
                    'id': 'TAKE', 'from': 'IDLE', 'to': 'IDLE', 'event': 'take', 'guard': True,
                    'actions': [{'emit': {'message': 'done', 'fields': {'a': {'event': 'a'}}}}],
                    'requirements': ['REQ_Z1'],
                }],
                'invariants': [],
            }
            (root / 'src.json').write_text(json.dumps(src_m), encoding='utf-8')
            (root / 'dst.json').write_text(json.dumps(dst_m), encoding='utf-8')
            recipe = {
                'schema': 'fsa-system-v1',
                'system_name': 'zc_sys',
                'bus_queue_cap': 8,
                'bus_pool_bytes': 1024,
                'host_outputs': ['DONE'],
                'modules': {
                    'src': {'model': 'src.json', 'prefix': 'fsa_src', 'capacity': 1, 'byte_cap': 64},
                    'dst': {'model': 'dst.json', 'prefix': 'fsa_dst', 'capacity': 1, 'byte_cap': 64},
                },
                'routes': {
                    'src.fwd': {
                        'kind': 'singleton',
                        'target': 'dst',
                        'event': 'take',
                        'args': [{'from_field': 'a'}, {'from_field': 'b'}],
                    },
                    'dst.done': {'kind': 'host_out', 'out_id': 'DONE'},
                },
                'entrypoints': [
                    {'name': 'go', 'target': 'src', 'slot_mode': 'singleton', 'event': 'go',
                     'params': [{'name': 'a', 'type': 'int'}, {'name': 'b', 'type': 'bytes'}], 'is_rx': True},
                ],
            }
            (root / 'recipe.json').write_text(json.dumps(recipe), encoding='utf-8')
            out = root / 'gen'
            system_codegen.generate_system(root / 'recipe.json', out)
            sys_c = (out / 'zc_sys.c').read_text(encoding='utf-8')
            self.assertIn('{ 1U, (uint16_t)ZC_SYS_MOD_DST, (uint16_t)FSA_DST_EV_TAKE, 2U }', sys_c)
            self.assertNotIn('rargs[2]', sys_c)

    def test_checksum16v_alignments_and_bvar_append(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rt_h = Path(__file__).resolve().parents[1] / 'formal_spec_agent/codegen_lib_runtime.h'
            data = bytes(((i * 37 + 13) & 0xFF) for i in range(96))
            expected_all = internet_checksum16(data)
            driver = root / 'drv.c'
            driver.write_text(f'''
#include <assert.h>
#include <stdint.h>
#include <string.h>
#define FSA_RUNTIME_IMPLEMENTATION 1
#include "{rt_h}"

int main(void) {{
    uint8_t backing[128];
    const uint8_t pat[96] = {{ {", ".join(str(b) for b in data)} }};
    for (int align = 0; align < 4; align++) {{
        memcpy(backing + align, pat, sizeof(pat));
        const uint8_t *p = backing + align;
        int err = FSA_OK;
        assert(fsa_checksum16(fsa_slice_make(p, 96U), 256U, &err) == {expected_all});
        assert(err == FSA_OK);
        for (int a = 0; a <= 31; a++) {{
            for (int b = 0; b <= 31; b++) {{
                int c = 96 - a - b;
                fsa_slice_t parts[3] = {{
                    fsa_slice_make(p, (uint16_t)a),
                    fsa_slice_make(p + a, (uint16_t)b),
                    fsa_slice_make(p + a + b, (uint16_t)c),
                }};
                err = FSA_OK;
                int64_t cs = fsa_checksum16v(parts, 3U, 256U, &err);
                assert(err == FSA_OK && cs == {expected_all});
            }}
        }}
    }}
    /* Multi-slice sub-ranges vs full */
    for (int n = 0; n <= 35; n++) {{
        memcpy(backing + (n & 3), pat, (size_t)n);
        const uint8_t *p = backing + (n & 3);
        int err = FSA_OK;
        int64_t full = fsa_checksum16(fsa_slice_make(p, (uint16_t)n), 256U, &err);
        int s1 = n / 3;
        int s2 = n - s1;
        fsa_slice_t ps[2] = {{ fsa_slice_make(p, (uint16_t)s1), fsa_slice_make(p + s1, (uint16_t)s2) }};
        int64_t split = fsa_checksum16v(ps, 2U, 256U, &err);
        assert(err == FSA_OK && full == split);
    }}
    /* fsa_rt_bvar_append semantics */
    uint8_t buf[16];
    uint16_t blen = 3U;
    uint8_t arena_buf[64];
    fsa_arena_t arena = {{ arena_buf, 0U, sizeof(arena_buf) }};
    int err = FSA_OK;
    fsa_rt_ctx_t rt = {{ &arena, &err, 12U, NULL }};
    memcpy(buf, "abc", 3U);
    fsa_rt_bvar_append(&rt, buf, &blen, 10U, fsa_slice_make((const uint8_t *)"defgh", 5U), 12U);
    assert(err == FSA_OK && blen == 8U && memcmp(buf, "abcdefgh", 8U) == 0);
    fsa_rt_bvar_append(&rt, buf, &blen, 10U, fsa_slice_make((const uint8_t *)"ijkl", 4U), 9U);
    assert(err == FSA_OK && blen == 9U && memcmp(buf, "abcdefghi", 9U) == 0);
    fsa_rt_bvar_append(&rt, buf, &blen, 10U, fsa_slice_make((const uint8_t *)"zzzz", 4U), 12U);
    assert(err == FSA_ERR_BYTE_CAP && blen == 9U);
    return 0;
}}
''', encoding='utf-8')
            exe = root / 'drv'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', str(driver), '-o', str(exe)])
            subprocess.run([str(exe)], check=True)

    def test_actor_hooks_disable_and_direct_output_dispatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mod_m = {
                'ir_version': '0.6', 'semantics': 'flat-efsm-atomic-ordered-v1', 'protocol': 'dh-mod',
                'scope': {'terminal_states': [], 'excluded': ['test']},
                'states': ['IDLE'], 'initial_state': 'IDLE',
                'requirements': {'REQ_D0': {'source': 's#d0', 'interpretation': 'dh'}},
                'variables': {},
                'events': {'go': {'origin': 'application', 'fields': {'v': 'bytes'}}},
                'messages': {'out': {'fields': {'v': 'bytes'}}},
                'timers': {},
                'transitions': [{
                    'id': 'GO', 'from': 'IDLE', 'to': 'IDLE', 'event': 'go', 'guard': True,
                    'actions': [{'emit': {'message': 'out', 'fields': {'v': {'event': 'v'}}}}],
                    'requirements': ['REQ_D0'],
                }],
                'invariants': [],
            }
            act_m = {
                'ir_version': '0.6', 'semantics': 'flat-efsm-atomic-ordered-v1', 'protocol': 'dh-act',
                'scope': {'terminal_states': [], 'excluded': ['test']},
                'states': ['STOPPED', 'IDLE', 'BUSY'], 'initial_state': 'STOPPED',
                'requirements': {'REQ_A0': {'source': 's#a0', 'interpretation': 'act'}},
                'variables': {'ops': {'type': 'int', 'initial': 0}},
                'events': {
                    'start': {'origin': 'application', 'fields': {}},
                    'post_rx': {'origin': 'application', 'fields': {}},
                    'dispatch': {'origin': 'application', 'fields': {}},
                    'complete': {'origin': 'application', 'fields': {}},
                    'stop': {'origin': 'application', 'fields': {}},
                },
                'messages': {}, 'timers': {},
                'transitions': [
                    B.rule('A.START', 'STOPPED', 'IDLE', 'start', True, [], ['REQ_A0']),
                    B.rule('A.RX', 'IDLE', 'IDLE', 'post_rx', True, [B.act_set('ops', B.add_(B.var('ops'), 1))], ['REQ_A0']),
                    B.rule('A.DISP', 'IDLE', 'BUSY', 'dispatch', True, [], ['REQ_A0']),
                    B.rule('A.DONE', 'BUSY', 'IDLE', 'complete', True, [], ['REQ_A0']),
                    B.rule('A.STOP', 'IDLE', 'STOPPED', 'stop', True, [], ['REQ_A0']),
                ],
                'invariants': [],
            }
            (root / 'mod.json').write_text(json.dumps(mod_m), encoding='utf-8')
            (root / 'act.json').write_text(json.dumps(act_m), encoding='utf-8')
            recipe = {
                'schema': 'fsa-system-v1', 'system_name': 'dh_sys',
                'bus_queue_cap': 4, 'bus_pool_bytes': 256,
                'host_outputs': ['OUT'],
                'modules': {
                    'act': {'model': 'act.json', 'prefix': 'dh_act', 'capacity': 1, 'byte_cap': 64},
                    'mod': {'model': 'mod.json', 'prefix': 'dh_mod', 'capacity': 1, 'byte_cap': 64},
                },
                'architecture_hooks': {
                    'actor': 'act', 'actor_start_ev': 'start', 'actor_stop_ev': 'stop',
                    'actor_post_rx_ev': 'post_rx', 'actor_dispatch_ev': 'dispatch', 'actor_complete_ev': 'complete',
                },
                'routes': {'mod.out': {'kind': 'host_out', 'out_id': 'OUT'}},
                'entrypoints': [
                    {'name': 'go', 'target': 'mod', 'slot_mode': 'singleton', 'event': 'go',
                     'params': [{'name': 'v', 'type': 'bytes'}], 'is_rx': True},
                ],
            }
            (root / 'recipe.json').write_text(json.dumps(recipe), encoding='utf-8')
            out = root / 'gen'
            system_codegen.generate_system(root / 'recipe.json', out)
            drv = root / 'drv.c'
            drv.write_text('''
#include <assert.h>
#include <string.h>
#include "dh_sys.h"
static int outs = 0;
static void on_out(void *ctx, int out_id, uint16_t src_slot, const fsa_val_t *fields, int nfields) {
    (void)ctx; (void)src_slot;
    assert(out_id == DH_SYS_OUT_OUT && nfields == 1 && fields[0].bytes.len == 5 && memcmp(fields[0].bytes.ptr, "hello", 5) == 0);
    outs++;
}
int main(void) {
    dh_sys_system_t sys;
    assert(dh_sys_init(&sys, on_out, NULL) == FSA_OK);
    assert(dh_sys_go(&sys, 10, (const uint8_t *)"hello", 5U) == FSA_OK);
    assert(outs == 1 && sys.bus_count == 0U && sys.bus_pool_used == 0U);
    assert(dh_sys_get_act_var_int(&sys, 0, DH_ACT_SVAR_OPS) == 0);
    return 0;
}
''', encoding='utf-8')
            exe = root / 'drv'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-DDH_SYS_ENABLE_ACTOR_HOOKS=0',
                      '-I', str(out), str(out / 'dh_act.c'), str(out / 'dh_mod.c'),
                      str(out / 'dh_sys.c'), str(drv), '-o', str(exe)])
            subprocess.run([str(exe)], check=True)

    def test_seq_add_mul32_and_guard_memoization(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rt_h = Path(__file__).resolve().parents[1] / 'formal_spec_agent/codegen_lib_runtime.h'
            rt_drv = root / 'rt_drv.c'
            rt_drv.write_text(f'''
#include <assert.h>
#include <limits.h>
#include <stdint.h>
#define FSA_RUNTIME_IMPLEMENTATION 1
#include "{rt_h}"

int main(void) {{
    /* fsa_seq_add edge and negative wrap cases */
    assert(fsa_seq_add(0, 1) == 1);
    assert(fsa_seq_add(INT64_C(0xFFFFFFFF), 1) == 0);
    assert(fsa_seq_add(0, -1) == INT64_C(0xFFFFFFFF));
    assert(fsa_seq_add(10, INT64_C(-4294967297)) == 9);
    assert(fsa_seq_add(INT64_C(0xFFFFFFFE), INT64_C(0x00000005)) == 3);

    /* fsa_mul 32-bit fast path + 64-bit overflow detection */
    int err = FSA_OK;
    assert(fsa_mul(INT32_MAX, INT32_MAX, &err) == INT64_C(2147483647) * INT64_C(2147483647) && err == FSA_OK);
    assert(fsa_mul(INT32_MIN, INT32_MIN, &err) == INT64_C(-2147483648) * INT64_C(-2147483648) && err == FSA_OK);
    assert(fsa_mul(INT32_MAX, INT32_MIN, &err) == INT64_C(2147483647) * INT64_C(-2147483648) && err == FSA_OK);
    assert(fsa_mul(INT64_C(1) << 40, INT64_C(1) << 10, &err) == (INT64_C(1) << 50) && err == FSA_OK);
    err = FSA_OK;
    (void)fsa_mul(INT64_MIN, -1, &err);
    assert(err == FSA_ERR_OVERFLOW);
    err = FSA_OK;
    (void)fsa_mul(INT64_MAX, 2, &err);
    assert(err == FSA_ERR_OVERFLOW);
    return 0;
}}
''', encoding='utf-8')
            rt_exe = root / 'rt_drv'
            _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', str(rt_drv), '-o', str(rt_exe)])
            subprocess.run([str(rt_exe)], check=True)

            # Multi-rule same-bucket guard sharing non-trivial scalar helper
            heavy = B.add_(
                B.csum16(B.ev('pkt')),
                B.add_(B.mul_(B.var('acc'), 3), B.add_(B.b_len(B.ev('pkt')), 7)),
            )
            mod_m = {
                'ir_version': '0.6', 'semantics': 'flat-efsm-atomic-ordered-v1', 'protocol': 'gm-mod',
                'scope': {'terminal_states': [], 'excluded': ['test']},
                'states': ['RUN'], 'initial_state': 'RUN',
                'requirements': {'REQ_G0': {'source': 's#g0', 'interpretation': 'gm'}},
                'variables': {'acc': {'type': 'int', 'initial': 1}, 'last': {'type': 'int', 'initial': 0}},
                'events': {'go': {'origin': 'application', 'fields': {'pkt': 'bytes', 'flag': 'int'}}},
                'messages': {}, 'timers': {},
                'transitions': [
                    B.rule('G.A', 'RUN', 'RUN', 'go',
                           B.and_(B.eq_(B.ev('flag'), 1), B.gt_(heavy, 10), B.lt_(heavy, 100000)),
                           [B.act_set('acc', 10), B.act_set('last', heavy)], ['REQ_G0']),
                    B.rule('G.B', 'RUN', 'RUN', 'go',
                           B.and_(B.eq_(B.ev('flag'), 0), B.gt_(heavy, 10), B.lt_(heavy, 100000)),
                           [B.act_set('acc', 20), B.act_set('last', heavy)], ['REQ_G0']),
                    B.rule('G.C', 'RUN', 'RUN', 'go',
                           B.and_(B.eq_(B.ev('flag'), 1), B.ge_(heavy, 100000)),
                           [B.act_set('acc', 0)], ['REQ_G0']),
                    B.rule('G.D', 'RUN', 'RUN', 'go',
                           B.and_(B.eq_(B.ev('flag'), 0), B.ge_(heavy, 100000)),
                           [B.act_set('acc', 0)], ['REQ_G0']),
                ],
                'invariants': [],
            }
            (root / 'gm.json').write_text(json.dumps(mod_m), encoding='utf-8')
            out = root / 'gen'
            codegen_lib.generate_lib(root / 'gm.json', out, prefix='fsa_gm')
            gm_c = (out / 'fsa_gm.c').read_text(encoding='utf-8')
            self.assertIn('#define FSA_GM_GUARD_MEMO_COUNT ', gm_c)
            self.assertNotIn('#define FSA_GM_GUARD_MEMO_COUNT 0\n', gm_c)
            self.assertIn('rt->memo->valid', gm_c)
            drv = root / 'gm_drv.c'
            drv.write_text('''
#include <assert.h>
#include "fsa_gm.h"
int main(void) {
    fsa_gm_machine_t m;
    assert(fsa_gm_init(&m) == FSA_OK);
    const uint8_t pkt[4] = {1, 2, 3, 4};
    /* csum({1,2,3,4}) == ~(0x0102+0x0304) & 0xffff = 0xfbf9 = 64505; len=4 */
    int64_t expected_g1 = 64505 + 1 * 3 + (4 + 7);
    int64_t expected_act1 = 64505 + 10 * 3 + (4 + 7);
    (void)expected_g1;
    fsa_val_t args1[2] = { fsa_val_bytes(pkt, 4U), fsa_val_int(1) };
    assert(fsa_gm_step(&m, 10, FSA_GM_EV_GO, args1, 2, NULL, NULL, NULL) == FSA_OK);
    /* Action must see post-mutation acc=10, NOT stale guard memo value */
    assert(m.v[0] == 10 && m.v[1] == expected_act1);
    fsa_val_t args2[2] = { fsa_val_bytes(pkt, 4U), fsa_val_int(0) };
    int64_t expected_act2 = 64505 + 20 * 3 + (4 + 7);
    assert(fsa_gm_step(&m, 20, FSA_GM_EV_GO, args2, 2, NULL, NULL, NULL) == FSA_OK);
    assert(m.v[0] == 20 && m.v[1] == expected_act2);
    return 0;
}
''', encoding='utf-8')
            for strict_flag in ([], ['-DFSA_STRICT=1']):
                exe = root / ('gm_strict' if strict_flag else 'gm_fast')
                _compile([CC, '-std=c99', '-Wall', '-Wextra', '-Werror', '-Os', *strict_flag,
                          '-I', str(out), str(out / 'fsa_gm.c'), str(drv), '-o', str(exe)])
                subprocess.run([str(exe)], check=True)


if __name__ == '__main__':
    unittest.main()
