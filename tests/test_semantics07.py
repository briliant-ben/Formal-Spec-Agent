import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from formal_spec_agent import ir_builder as B
from formal_spec_agent.codegen_lib import generate_lib
from protocol_lab.ir import Machine, IntegerOverflow, evaluate
from test_locals07 import sample


def timed():
    m = sample()
    m["timers"] = {"z": {"event": "expireZ"}, "a": {"event": "expireA"}}
    m["events"].update(start=dict(origin="application", fields={}),
                       expireZ=dict(origin="timer", fields={}), expireA=dict(origin="timer", fields={}))
    m["transitions"].append(B.rule("start", "S", "S", "start", True,
                                  [B.act_arm("z", 5), B.act_arm("a", 5)], ["R"]))
    for name, value in [("expireZ", 2), ("expireA", 1)]:
        actions = [B.act_let("saved", B.var("buf")), B.act_set("buf", B.bytes_lit([value])),
                   B.act_emit("out", n=value, data=B.local("saved"))]
        m["transitions"].append(B.rule(name, "S", "S", name, True, actions, ["R"]))
    return m


class SemanticsTests(unittest.TestCase):
    def test_short_circuit(self):
        unused = B.ev("unavailable")
        for e, expected in [(B.ite_(True, 4, unused), 4), (B.ite_(False, unused, 5), 5),
                            (B.and_(False, unused), False), (B.or_(True, unused), True),
                            (B.implies_(False, unused), True)]:
            self.assertEqual(evaluate(e, None, {"fields": {}}), expected)

    def test_i64_is_optional(self):
        maximum = 2**63 - 1
        m = Machine(timed(), checked_i64=True)
        for x in (B.add_(maximum, 1), B.sub_(-2**63, 1), B.mul_(-2**63, -1)):
            with self.assertRaises(IntegerOverflow):
                evaluate(x, m)
            self.assertEqual(evaluate(B.ite_(False, x, 3), m), 3)
        self.assertEqual(evaluate(B.add_(maximum, 1), Machine(sample())), 2**63)
        self.assertEqual(evaluate(B.seq_add_(B.seq_lit(1), maximum), m), 0)
        self.assertEqual(evaluate(B.pack32be(-1), m), [255] * 4)
        with self.assertRaises(IntegerOverflow):
            m.dispatch("start", {}, maximum - 4)
        self.assertEqual((m.now_ms, m.trace, m.timers), (0, [], {}))
        m.dispatch("start", {}, maximum - 5)
        self.assertEqual(m.timers["a"], maximum)

    def test_tie_failure_rollback_and_retry(self):
        m = Machine(timed(), checked_i64=True)
        m.dispatch("start")
        before = m.snapshot()
        with self.assertRaises(IntegerOverflow):
            m.dispatch("go", {"$local0": 2**63-1}, 5)
        self.assertEqual(m.snapshot(), before)
        self.assertEqual((len(m.trace), m.now_ms), (1, 0))
        m.dispatch("go", {"$local0": 5}, 5)
        self.assertEqual([r["transition"] for r in m.trace], ["start", "expireA", "expireZ", "go"])
        self.assertEqual([r["emitted"][0]["fields"]["data"] for r in m.trace[1:]],
                         [[7, 8], [1], [2]])

    @unittest.skipUnless(shutil.which("cc"), "cc required")
    def test_timer_batch_is_atomic(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = B.validate_and_dump(timed(), root / "input.json")
            generate_lib(path, root / "lib", prefix="audit", fast_dispatch=True)
            (root / "lib/main.c").write_text(DRIVER)
            subprocess.run(["cc", "-std=c99", "-Werror", "-Wall", "-Wextra", "-Os",
                            "-DFSA_STRICT=1", "audit.c", "main.c", "-o", "run"],
                           cwd=root / "lib", check=True)
            p = subprocess.run(["./run"], cwd=root / "lib")
            self.assertEqual(p.returncode, 0, "C driver failed at source line " + str(p.returncode))


DRIVER = r"""
#include "audit.h"
#define CHECK(x) do { if (!(x)) return __LINE__; } while(0)
static int calls, values[4], first[4];
static void receive(void *ctx, int id, const fsa_val_t *v, int count) {
    (void)ctx; (void)id; (void)count;
    if (calls < 4) {
        values[calls] = (int)v[0].i64;
        first[calls] = v[1].bytes.ptr[0];
    }
    calls++;
}
int main(void) {
    audit_machine_t m;
    int rule = -1;
    CHECK(audit_init(&m) == FSA_OK);
    CHECK(audit_step(&m, 0, AUDIT_EV_START, NULL, 0, receive, NULL, NULL) == FSA_OK);
    fsa_val_t input = fsa_val_int(INT64_MAX);
    CHECK(audit_step(&m, 5, AUDIT_EV_GO, &input, 1, receive, NULL, &rule) == -FSA_ERR_OVERFLOW);
    CHECK(calls == 0);
    CHECK(rule == -1 && audit_next_due_ms(&m) == 5 && m.now_ms == 0);
    input = fsa_val_int(5);
    CHECK(audit_step(&m, 5, AUDIT_EV_GO, &input, 1, receive, NULL, &rule) == FSA_OK);
    CHECK(calls == 3 && values[0] == 1 && values[1] == 2 && values[2] == 8);
    CHECK(first[0] == 7 && first[1] == 1 && first[2] == 2);
    CHECK(audit_next_due_ms(&m) == -1 && rule == 0);
    return 0;
}
"""
