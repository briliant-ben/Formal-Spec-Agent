"""Time the same typed contract on tree and DAG inputs in isolated workspaces."""
import json
from pathlib import Path
import shutil
import sys
from time import perf_counter

from formal_spec_agent import lean_backend as gate
from protocol_lab.json_dag import compact, encode
from protocol_lab.ir import load


def run(root, mode):
    workspace = root / mode
    shutil.copytree(Path(__file__).resolve().parents[1] / "examples/lean-typed-efsm", workspace)
    model = workspace / "model.json"
    task = workspace / "task.json"
    if mode == "dag":
        model.write_text(compact(encode(load(model))) + "\n")
        data = json.loads(task.read_text())
        data["model_sha256"] = gate.sha(model)
        task.write_text(json.dumps(data, indent=2) + "\n")
    # Keep the approved Lean source digest unchanged.
    start = perf_counter()
    result = gate.check(task, workspace, root / (mode + "-checked"),
                        workspace / "proofs.json", gate.sha(task), shutil.which("lean"))
    if result["status"] != "checked_typed_efsm_contract" or len(result["goals"]) != 14:
        raise ValueError(result["status"])
    print(mode, len(result["goals"]), round(perf_counter() - start, 3), flush=True)


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    root.mkdir()
    for mode in ("tree", "dag"):
        run(root, mode)
