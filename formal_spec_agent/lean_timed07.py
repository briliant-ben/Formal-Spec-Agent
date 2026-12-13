"""Lean kernel certificates for finite IR 0.7 command sequences."""
import argparse
import json
from pathlib import Path

from protocol_lab.ir import load, validate
from .lean_backend import number
from .lean_batch import BatchView, MODULES as BATCH_MODULES
from .lean_examples07 import _verify, _recheck
from .lean_locals import action_sources
from .lean_typed import KINDS, View
from .semantic import Session

MODULES = (*BATCH_MODULES, "LocalActions", "Timed07")
AUDIT = ("initial_valid",) + tuple("FormalSpecAgent.Timed07." + name for name in
    ("execute_invariant", "step_valid", "committed_valid", "progress", "probe_sound", "attempt_sound", "rollback", "replay_sound", "checked"))


def slots(types):
    return "[" + ", ".join(f"(.{KINDS[k]}, {i})" for i, k in enumerate(types)) + "]"


def lookup(values, default="[]"):
    return "".join(f"if n = {i} then {value} else " for i, value in enumerate(values)) + default


class TimedView(BatchView):
    def __init__(self, model):
        self.m = model
        self.events = list(model["events"])
        self.messages = list(model["messages"])
        self.timers = sorted(model["timers"])
        # Share only the old expression vocabulary, never its action translation.
        self.v = View(dict(model, ir_version="0.6", transitions=[]))
        self.v.timers = self.timers

    def program(self):
        lines = ["import Timed07", "set_option maxRecDepth 16384", "set_option maxHeartbeats 8000000",
                 "open FormalSpecAgent FormalSpecAgent.TypedMachine FormalSpecAgent.Timed07"]
        rules, code = [], []
        for i, source in enumerate(action_sources(self.m)):
            body = source.split("namespace Approved", 1)[1].rsplit("end Approved", 1)[0]
            lines.append(f"namespace Action{i}" + body + f"end Action{i}")
            code.append(f"Action{i}.code")
            r = self.m["transitions"][i]
            guard = self.v.expr(r["guard"], r["event"])
            rules.append(f'{{ id := {i}, source := {self.v.states.index(r["from"])}, '
                         f'target := {self.v.states.index(r["to"])}, event := {self.events.index(r["event"])}, '
                         f'guard := e{guard}, actions := [] }}')
        inv = ", ".join("e" + str(self.v.expr(x["assert"])) for x in self.m["invariants"])
        events = self.m["events"]
        ext = [i for i, name in enumerate(self.events) if events[name]["origin"] != "timer"]
        timers = lookup((self.events.index(self.m["timers"][t]["event"]) for t in self.timers), "0")
        schemas = lookup(slots(events[name]["fields"].values()) for name in self.events)
        values = slots(x["type"] for x in self.m["variables"].values())
        lines.extend([self.v.source().split("namespace Approved", 1)[1],
                      f"def schema : Schema := {values}",
                      f"def eventSchemas (n : Nat) : Schema := {schemas}",
                      "def program : Program := {",
                      f'  schema := {{ rules := [{", ".join(rules)}], invariants := [{inv}],',
                      f"              externalEvents := {ext}, timerEvents := fun n => {timers} }},",
                      f"  code := fun n => {lookup(code)} }}"])
        return lines

    def operation(self, step):
        kind, time = step["kind"], number(step["at_ms"])
        base = {"kind", "at_ms", "expected"}
        if kind in ("tick", "timer") and set(step) == base:
            return f".{kind} {time}"
        if kind != "dispatch" or set(step) != base | {"event", "fields"}:
            raise ValueError("Invalid timed operation")
        name = step["event"]
        schema = self.m["events"][name]["fields"]
        if type(step["fields"]) is not dict or set(step["fields"]) != set(schema):
            raise ValueError("Event fields differ")
        return f'.dispatch {self.events.index(name)} {self.v.values(step["fields"], schema)} {time}'


def generate(model, cases):
    validate(model)
    if model["ir_version"] != "0.7" or not cases:
        raise ValueError("Expected nonempty IR 0.7 sequences")
    Session(model, cases)
    view = TimedView(model)
    lines = view.program()
    initial = view.snapshot(cases[0]["initial"])
    lines.extend(["def start : Snapshot := " + initial,
                  "theorem initial_valid : invariantsHold program.schema start = true := by decide"])
    for j, case in enumerate(cases):
        ops, expected, before = [], [], "start"
        for op in case["steps"]:
            ops.append(view.operation(op))
            e = op["expected"]
            expected.append(view.expected(e, before, op))
            if e["status"] == "ok":
                before = view.snapshot(e["after"])
        lines.extend([f'def ops{j} : List Command := [{", ".join(ops)}]',
                      f'def want{j} : List BatchObserve.Outcome := [{", ".join(expected)}]',
                      f"theorem example{j} : observations schema eventSchemas start "
                      f"(play program start ops{j}) = want{j} := by",
                      f"  apply checked program start 513 ops{j} schema eventSchemas want{j}",
                      "  decide +kernel", f"#print axioms example{j}"])
    lines.extend("#print axioms " + name for name in AUDIT)
    return "\n".join(lines) + "\n"


def verify(model, cases, out):
    return _verify(model, cases, out, MODULES, generate, "finite timed sequences", AUDIT)


def recheck(model, cases, previous, fresh, expected_hash):
    return _recheck(model, cases, previous, fresh, expected_hash, MODULES, verify)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model")
    parser.add_argument("cases", type=Path)
    parser.add_argument("fresh")
    parser.add_argument("--recheck", nargs=2, metavar=("PREVIOUS", "PIN"))
    args = parser.parse_args()
    model, cases = load(args.model), json.loads(args.cases.read_text())
    if args.recheck:
        old, pin = args.recheck
        report = recheck(model, cases, old, args.fresh, pin)
    else:
        report = verify(model, cases, args.fresh)
    print(len(report["axioms"]), "sequences checked", report["proof_input_sha256"])
