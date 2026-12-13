"""Cross-check the same typed expressions under three signed-64 evaluation paths."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from formal_spec_agent import ir_builder as B, lean_backend as gate
from formal_spec_agent.codegen_lib import generate_lib
from formal_spec_agent.lean_typed import View
from protocol_lab.ir import Machine, IntegerOverflow
from test_lean_locals07 import LEAN
from test_locals07 import sample

HI, LO = 2**63 - 1, -(2**63)
X = B.ev("$local0")
BAD = B.add_(X, 1)
VECTORS = [
    (B.add_(X, 1), HI - 1, HI),
    (BAD, HI, None),
    (B.sub_(BAD, 1), HI, None),
    (B.sub_(X, 1), LO, None),
    (B.mul_(X, -1), LO, None),
    (B.mul_(X, 0), LO, 0),
    (B.mul_(X, 2), LO // 2, LO),
    (B.ite_(B.eq_(X, HI), 4, BAD), HI, 4),
    (B.ite_(B.and_(B.ne_(X, HI), B.eq_(BAD, 0)), 0, 1), HI, 1),
    (B.ite_(B.or_(B.eq_(X, HI), B.eq_(BAD, 0)), 1, 0), HI, 1),
    (B.ite_(B.implies_(B.ne_(X, HI), B.eq_(BAD, 0)), 1, 0), HI, 1),
    (B.seq_dist_(B.seq_lit(0), B.seq_add_(B.seq_lit(1), X)), HI, 0),
    (B.b_at(B.pack32be(X), 0), -1, 255),
    (B.b_at(B.pack16be(X), 1), LO, 0),
]


def numeric():
    model = sample()
    model["events"]["go"]["fields"]["index"] = "int"
    model["transitions"] = [
        B.rule("r" + str(i), "S", "S", "go", B.eq_(B.ev("index"), i),
               [B.act_let("x", expr), B.act_set("n", B.local("x"))], ["R"])
        for i, (expr, _, _) in enumerate(VECTORS)]
    return model


class ArithmeticTests(unittest.TestCase):
    def test_checked_reference(self):
        for i, (_, x, expected) in enumerate(VECTORS):
            m = Machine(numeric(), checked_i64=True)
            with self.subTest(index=i):
                fields = {"index": i, "$local0": x}
                if expected is None:
                    with self.assertRaises(IntegerOverflow):
                        m.dispatch("go", fields)
                    self.assertEqual(m.values["n"], 3)
                else:
                    m.dispatch("go", fields)
                    self.assertEqual(m.values["n"], expected)

    @unittest.skipUnless(shutil.which("cc"), "cc required")
    def test_native(self):
        from protocol_lab.codegen import integer
        with tempfile.TemporaryDirectory() as tmp:
            path = B.validate_and_dump(numeric(), Path(tmp) / "model.json")
            root = Path(tmp) / "code"
            generate_lib(path, root, prefix="num")
            lines = ['#include "num.h"', 'int main(void) {']
            for i, (_, x, expected) in enumerate(VECTORS):
                result = "-FSA_ERR_OVERFLOW" if expected is None else "FSA_OK"
                value = integer(3 if expected is None else expected)
                lines += ["{ num_machine_t m; if (num_init(&m)) return 100;",
                          f"fsa_val_t a[] = {{fsa_val_int({integer(x)}), fsa_val_int({i})}};",
                          f"if (num_step(&m,0,0,a,2,NULL,NULL,NULL) != {result}) return {i+1};",
                          f"if (m.v[NUM_SVAR_N] != {value}) return {i+51}; }}"]
            (root / "main.c").write_text("\n".join(lines + ["return 0;}"]))
            subprocess.run(["cc", "-std=c99", "-Werror", "-Wall", "-Wextra", "-O2",
                            "-fsanitize=undefined", "-fno-sanitize-recover=all",
                            "num.c", "main.c", "-o", "run"], cwd=root, check=True)
            result = subprocess.run(["./run"], cwd=root)
            self.assertEqual(result.returncode, 0, "C status offset 1 or value offset 51")

    @unittest.skipUnless(LEAN, "Lean required")
    def test_kernel(self):
        view = View(dict(numeric(), ir_version="0.6", transitions=[]))
        goals = []
        for i, (expr, x, expected) in enumerate(VECTORS):
            node = view.expr(expr, "go")
            ctx = view.context(dict(variables={}, fields={"$local0": x, "index": i},
                                    state="S", active_timers=[]), "go")
            rhs = "none" if expected is None else f"some ({expected})"
            goals.append(f"theorem v{i} : checked e{node} {ctx} = {rhs} := by decide")
            goals.append(f"#print axioms Approved.v{i}")
        names = ["success", "add_range", "unselected_branch"]
        goals.extend("#print axioms FormalSpecAgent.CheckedInt." + n for n in names)
        source = view.source().replace("import TypedIR", "import CheckedInt")
        source += "\nopen FormalSpecAgent.CheckedInt\n" + "\n".join(goals) + "\nend Approved\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("Foundation", "ValueOps", "TypedIR", "CheckedInt", "Audit"):
                path = root / (name + ".lean")
                if name == "Audit":
                    path.write_text(source)
                else:
                    shutil.copyfile(gate.HERE / "lean" / path.name, path)
                result = subprocess.run([LEAN, "-o", name + ".olean", path.name], cwd=root,
                                        env=dict(PATH=os.defpath, LEAN_PATH=tmp, LANG="C.UTF-8"),
                                        capture_output=True, text=True, timeout=180)
                self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1800])
            for name in [f"Approved.v{i}" for i in range(len(VECTORS))] + [
                    "FormalSpecAgent.CheckedInt." + n for n in names]:
                self.assertLessEqual(set(gate.read_axioms(result.stdout, name)), gate.AXIOMS)
