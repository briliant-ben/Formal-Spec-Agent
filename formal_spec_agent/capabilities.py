"""Report per-model backend admission, separately from proof or compilation."""
import argparse
import json
from pathlib import Path

from protocol_lab import codegen
from protocol_lab.typed_dag import compile_graph
from protocol_lab.ir import Machine, load, validate
from . import codegen_lib, lean_timed07, lean_examples07, lean_timed_contracts
from .lean_locals import GraphView, action_sources
from .lean_machine import MachineView
from .lean_typed import View
from .lean_typed_efsm import TypedEfsmView


def inspect_model(model, cases=None):
    validate(model)
    rows = {}

    def probe(name, scope, check, arithmetic="mathematical"):
        row = dict(scope=scope, integers=arithmetic)
        try:
            check()
            row["status"] = "accepted"
        except (ValueError, KeyError, TypeError) as exc:
            row.update(status="rejected", reason=str(exc))
        rows[name] = row

    probe("typed-dag", "compile typed expression roots", lambda: compile_graph(model))
    probe("python", "initialization and invariant checks", lambda: Machine(model))
    probe("python-i64", "initialization and invariant checks", lambda: Machine(model, checked_i64=True),
          "checked-i64")
    probe("c99-library", "render with default strict settings", lambda: codegen_lib.render(model),
          "signed-i64 with resource limits")
    probe("native-line", "line interface admission", lambda: codegen.admit(model), "signed-i64")
    expression_view = GraphView.from_model if model["ir_version"] == "0.6" else View
    probe("lean-expressions", "build typed expression view", lambda: expression_view(model).build())
    probe("lean-machine", "generate scheduled microsteps", lambda: MachineView(model).source())
    probe("lean-contracts", "generate timer-free typed contracts", lambda: TypedEfsmView(model).source())
    probe("lean-timed", "generate scheduler obligations", lambda: lean_timed_contracts.render(model))

    def actions():
        if model["ir_version"] != "0.7" or not model["transitions"]:
            raise ValueError("Requires IR 0.7 with at least one rule")
        for _ in action_sources(model):
            pass

    probe("lean-actions07", "generate ordered action lists only", actions)
    if cases is None and model["ir_version"] == "0.7":
        rows["lean-timed07"] = dict(scope="finite timed sequences", integers="mathematical",
                                    status="needs_cases")
    else:
        probe("lean-timed07", "generate finite timed sequences", lambda: lean_timed07.generate(model, cases))
    if cases is None and model["ir_version"] == "0.7" and not model["timers"]:
        rows["lean-examples07"] = dict(scope="finite single dispatch", integers="mathematical",
                                       status="needs_cases")
    else:
        probe("lean-examples07", "generate finite example goals", lambda: lean_examples07.generate(model, cases))
    return dict(schema="backend-admission-v1", protocol=model["protocol"], version=model["ir_version"],
                semantics=model["semantics"], actions=sorted({next(iter(a))
                    for r in model["transitions"] for a in r["actions"]}),
                timers=len(model["timers"]), backends=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--cases", type=Path)
    args = parser.parse_args()
    cases = json.loads(args.cases.read_text()) if args.cases else None
    print(json.dumps(inspect_model(load(args.model), cases), indent=2))
