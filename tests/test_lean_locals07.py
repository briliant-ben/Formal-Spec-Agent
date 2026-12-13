import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from formal_spec_agent import lean_backend as gate
from formal_spec_agent.lean_locals import action_source
from test_locals07 import sample

LEAN = os.environ.get("FSA_LEAN") or shutil.which("lean")


@unittest.skipUnless(LEAN, "Lean required")
class LocalProofs(unittest.TestCase):
    def test_actions(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = dict(PATH=os.defpath, LEAN_PATH=tmp, LANG="C.UTF-8")
            for mod in ("Foundation", "ValueOps", "TypedIR", "TypedMachine", "LocalActions", "Audit"):
                path = root / (mod + ".lean")
                if mod == "Audit":
                    audit = Path(__file__).parent / "lean/LocalActionsAudit.lean"
                    path.write_text(action_source(sample(), "go") + audit.read_text())
                else:
                    shutil.copyfile(gate.HERE / "lean" / path.name, path)
                result = subprocess.run([LEAN, "-o", mod + ".olean", path.name], cwd=root,
                                        env=env, text=True, capture_output=True, timeout=120)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertNotIn("sorry", result.stdout)
            names = ["snapshot_and_emit"] + ["FormalSpecAgent.LocalActions." + n
                                              for n in ("legacy", "capture", "public_field", "discard")]
            for name in names:
                self.assertLessEqual(set(gate.read_axioms(result.stdout, name)), gate.AXIOMS)
