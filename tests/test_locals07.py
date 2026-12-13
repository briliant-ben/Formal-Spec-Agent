from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from formal_spec_agent import ir_builder as B
from formal_spec_agent.codegen_lib import generate_lib
from protocol_lab.codegen import admit, Unsupported
from protocol_lab.ir import Machine, ModelError, validate
from protocol_lab.json_dag import compact, encode, decode
from protocol_lab.promote import promote


def sample():
    actions = [
        B.act_let("old", B.var("buf")), B.act_set("buf", B.bytes_lit([9])),
        B.act_let("saved", B.var("n")), B.act_set("n", B.ev("$local0")),
        B.act_let("sum", B.add_(B.local("saved"), B.var("n"))),
        B.act_set("n", B.local("sum")),
        B.act_emit("out", n=B.local("sum"), data=B.local("old")),
    ]
    return dict(ir_version="0.7", protocol="capture", semantics="flat-efsm-atomic-ordered-v1",
                scope=dict(terminal_states=[], excluded=[]), states=["S"], initial_state="S",
                requirements={"R": dict(source="fixture", interpretation="Capture old values")},
                variables=dict(n=dict(type="int", initial=3), buf=dict(type="bytes", initial=[7, 8])),
                events={"go": dict(origin="application", fields={"$local0": "int"})},
                messages=dict(out=dict(fields=dict(n="int", data="bytes"))),
                timers={}, transitions=[B.rule("go", "S", "S", "go", True, actions, ["R"])],
                invariants=[])


class LocalTests(unittest.TestCase):
    def test_capture_and_rebind(self):
        m = Machine(decode(encode(sample())))
        for n, data in [(8, [7, 8]), (13, [9])]:
            m.dispatch("go", {"$local0": 5})
            self.assertEqual(m.trace[-1]["emitted"][0]["fields"], dict(n=n, data=data))
            self.assertEqual(m.values, dict(n=n, buf=[9]))
            self.assertEqual(m.trace[-1]["event"]["fields"], {"$local0": 5})

    def test_scope(self):
        for case in ("guard", "forward", "duplicate", "self", "type", "legacy", "escape"):
            model = sample()
            r = model["transitions"][0]
            a = r["actions"]
            if case == "guard":
                r["guard"] = B.eq_(B.local("saved"), 1)
            elif case == "forward":
                a.reverse()
            elif case == "duplicate":
                a.append(a[0])
            elif case == "self":
                a.insert(0, B.act_let("x", B.local("x")))
            elif case == "type":
                a.append(B.act_set("n", B.local("old")))
            elif case == "legacy":
                model["ir_version"] = "0.6"
            else:
                model["transitions"].append(dict(r, id="other", actions=[a[-1]]))
            with self.subTest(case=case), self.assertRaises(ModelError):
                validate(model)

    def test_no_implicit_legacy_support(self):
        with self.assertRaises(Unsupported):
            admit(sample())

    def test_promotion_requires_dominance(self):
        m = sample()
        m["ir_version"] = "0.6"
        r = m["transitions"][0]
        r["actions"] = [B.act_set("n", B.add_(B.var("n"), 1))]
        with self.assertRaisesRegex(ModelError, "before binding"):
            promote(m, ["n"])
        r["actions"].insert(0, B.act_set("n", 3))
        self.assertNotIn("n", promote(m, ["n"])["variables"])
        self.assertIn("n", m["variables"])

    @unittest.skipUnless(shutil.which("cc"), "requires cc")
    def test_c_capture_and_overflow(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            path = root / "model.json"
            path.write_text(compact(encode(sample())))
            for fast in (False, True):
                out = root / str(fast)
                generate_lib(path, out, prefix="cap", fast_dispatch=fast)
                (out / "driver.c").write_text(DRIVER)
                subprocess.run(["cc", "-Wall", "-Wextra", "-Werror", "-std=c99", "-Os",
                                "driver.c", "cap.c", "-o", "test"], cwd=out, check=True)
                subprocess.run(["./test"], cwd=out, check=True)


DRIVER = r"""
#include <assert.h>
#include "cap.h"
static int calls;
static void receive(void *ctx, int id, const fsa_val_t *v, int n) {
    (void)ctx;
    assert(id == CAP_MSG_OUT && n == 2);
    assert(v[0].i64 == (calls ? 13 : 8));
    assert(v[1].bytes.len == (calls ? 1 : 2));
    assert(v[1].bytes.ptr[0] == (calls ? 9 : 7));
    ++calls;
}
int main(void) {
    cap_machine_t m;
    assert(cap_init(&m) == FSA_OK);
    fsa_val_t arg = fsa_val_int(5);
    for (int i = 0; i < 2; ++i)
        assert(cap_step(&m, i, CAP_EV_GO, &arg, 1, receive, NULL, NULL) == FSA_OK);
    assert(calls == 2 && m.v[CAP_SVAR_N] == 13);
    arg = fsa_val_int(INT64_MAX);
    assert(cap_step(&m, 3, CAP_EV_GO, &arg, 1, receive, NULL, NULL) == -FSA_ERR_OVERFLOW);
    assert(calls == 2);
#if CAP_ATOMIC_ROLLBACK
    assert(m.v[CAP_SVAR_N] == 13);
#endif
    return 0;
}
"""
