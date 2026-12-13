"""Kernel-check finite, timer-free, single-dispatch IR 0.7 examples."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from protocol_lab.ir import load, validate
from . import lean_backend as gate, evidence
from .lean_locals import action_sources
from .lean_machine import packed
from .lean_typed import KINDS, View
from .semantic import Session, digest

MODULES = ("Foundation", "ValueOps", "TypedIR", "TypedMachine", "MachineObserve", "LocalActions")


def generate(model, cases):
    validate(model)
    if model["ir_version"] != "0.7" or model["timers"] or not cases:
        raise ValueError("Expected nonempty timer-free IR 0.7 examples")
    # Independently reject malformed or mismatched external oracles.
    Session(model, cases)
    rules = model["transitions"]
    view = View(dict(model, ir_version="0.6", transitions=[]))
    schema = {k: x["type"] for k, x in model["variables"].items()}
    slots = ", ".join(f"(.{KINDS[k]}, {i})" for i, k in enumerate(schema.values()))
    guards = [view.expr(r["guard"], r["event"]) for r in rules]
    invariants = [view.expr(x["assert"]) for x in model["invariants"]]
    lines = ["import MachineObserve", "import LocalActions", "set_option maxRecDepth 16384",
             "set_option maxHeartbeats 4000000", "open FormalSpecAgent.TypedMachine",
             "open FormalSpecAgent.MachineObserve FormalSpecAgent.LocalActions"]
    for i, source in enumerate(action_sources(model)):
        body = source.split("namespace Approved", 1)[1]
        lines.append(f"namespace Action{i}" + body.rsplit("end Approved", 1)[0] + f"end Action{i}")
    lines.extend([view.source().split("namespace Approved", 1)[1],
                  f"def schema07 : List (FormalSpecAgent.TypedIR.Kind × Nat) := [{slots}]"])
    initial = {k: x["initial"] for k, x in model["variables"].items()}
    states = model["states"]

    def snapshot(values, state, time):
        return ("({ values := " + view.values(values, schema) +
                f", state := {states.index(state)}, now := {time}, timers := [] }} : Snapshot)")

    for j, case in enumerate(cases):
        step, = case["steps"]
        if step["kind"] != "dispatch" or type(step["at_ms"]) is not int or step["at_ms"] < 0:
            raise ValueError("Expected one timed dispatch")
        event = step["event"]
        entry, = step["expected"]["trace"]
        expected = step["expected"]["after"]
        ri = next(i for i, r in enumerate(rules) if r["id"] == entry["rule"])
        start = snapshot(initial, model["initial_state"], step["at_ms"])
        after = snapshot(expected["variables"], expected["state"], expected["now_ms"])
        fields = view.values(step["fields"], model["events"][event]["fields"])
        active = [i for i, r in enumerate(rules) if r["event"] == event and r["from"] == model["initial_state"]]
        tests = [f"(eval start fields e{guards[i]} == {str(i == ri).lower()})" for i in active]
        tests += [f"eval start fields e{n}" for n in invariants]
        messages = []
        for msg in entry["emitted"]:
            name = msg["message"]
            pairs = [f'({n}, {packed(msg["fields"][k], ty)})'
                     for n, (k, ty) in enumerate(model["messages"][name]["fields"].items())]
            messages.append(f'({list(model["messages"]).index(name)}, [{", ".join(pairs)}])')
        checks = [f"eval final zeroValues e{n}" for n in invariants]
        checks += [f"snapshot schema07 final == snapshot schema07 {after}",
                   f'msgs.map message == ([{", ".join(messages)}] : List SeenMessage)']
        lines.extend([f"def check{j} : Bool :=", f"  let start := {start}", f"  let fields := {fields}",
                      "  " + " && ".join(tests) + " &&",
                      f"    match run Action{ri}.code start fields [] with",
                      "    | .error _ => false", "    | .ok (next, msgs) =>",
                      f'      let final := {{ next with state := {states.index(rules[ri]["to"])} }}',
                      "      " + " && ".join(checks),
                      f"theorem example{j} : check{j} = true := by decide",
                      f"#print axioms example{j}"])
    return "\n".join(lines) + "\n"


def verify(model, cases, out):
    return _verify(model, cases, out, MODULES, generate, "finite single dispatch")


def _verify(model, cases, out, modules, render, scope, extra=()):
    out = Path(out).resolve()
    out.mkdir()
    lean = os.environ.get("FSA_LEAN") or shutil.which("lean")
    if not lean:
        raise ValueError("Missing Lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.35.0,"):
        raise ValueError(version)
    env = dict(PATH=os.defpath, LEAN_PATH=str(out), LANG="C.UTF-8")
    flags = ("-o",)
    baseline = evidence.dependencies(evidence.PROOF)
    source = render(model, cases)
    inputs = evidence.proof_inputs(model, cases, lean, version, modules, source, flags)
    if baseline != inputs["adapters"]:
        raise ValueError("Adapter changed during lowering")
    hashes = {}
    for name in (*modules, "Examples"):
        path = out / (name + ".lean")
        if name == "Examples":
            path.write_text(source)
        else:
            shutil.copyfile(gate.HERE / "lean" / path.name, path)
        hashes[name] = hashlib.sha256(path.read_bytes()).hexdigest()
        result = subprocess.run([lean, *flags, name + ".olean", path.name], env=env, cwd=out,
                                capture_output=True, text=True, timeout=240)
        (out / (name + ".log")).write_text(result.stdout + result.stderr)
        if result.returncode or "sorry" in result.stdout:
            raise ValueError(f"Lean rejected {path}")
    expected = {m: inputs["modules"]["formal_spec_agent/lean/" + m + ".lean"] for m in modules}
    expected["Examples"] = inputs["generated"]
    if (hashes != expected or any(evidence.file_hash(out / (m + ".lean")) != h for m, h in expected.items())
            or inputs != evidence.proof_inputs(model, cases, lean, version, modules, source, flags)):
        raise ValueError("Proof inputs changed during Lean check")
    if len({case["id"] for case in cases}) != len(cases):
        raise ValueError("Duplicate case IDs")
    audit = {case["id"]: gate.read_axioms(result.stdout, f"example{i}") for i, case in enumerate(cases)}
    report = dict(scope=scope, revision=digest(model), cases=digest(cases),
                  lean=version, sources=hashes, axioms=audit, inputs=inputs,
                  proof_input_sha256=evidence.proof_hash(inputs))
    if extra:
        report["theorems"] = {name: gate.read_axioms(result.stdout, name) for name in extra}
    (out / "report.json").write_text(json.dumps(report, indent=2))
    return report


def recheck(model, cases, previous, fresh, expected_hash):
    """Require an independently retained pin and re-run the kernel in a fresh directory."""
    return _recheck(model, cases, previous, fresh, expected_hash, MODULES, verify)


def _recheck(model, cases, previous, fresh, expected_hash, modules, verify):
    previous = Path(previous)
    old = json.loads((previous / "report.json").read_text())
    if old["proof_input_sha256"] != expected_hash or evidence.proof_hash(old["inputs"]) != expected_hash:
        raise ValueError("Evidence pin mismatch")
    for module in (*modules, "Examples"):
        if evidence.file_hash(previous / (module + ".lean")) != old["sources"][module]:
            raise ValueError("Retained source differs: " + module)
    current = verify(model, cases, fresh)
    if current != old:
        raise ValueError("Fresh proof differs from retained evidence")
    return current


if __name__ == "__main__":
    report = verify(load(sys.argv[1]), json.loads(Path(sys.argv[2]).read_text()), sys.argv[3])
    print(len(report["axioms"]), "finite examples checked")
