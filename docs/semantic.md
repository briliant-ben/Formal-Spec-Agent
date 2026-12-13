# Agent edits and checked examples

Run from the checkout with Python 3.12 and Lean 4.35.0 on PATH. Start with
the [ACK-1 fixture](hir.md). The commands below use a fresh output root.

```sh
cases="$HOME/Project/Formal-WiFi/ack1/cases.json"
python3 -m formal_spec_agent.semantic ../ack-new/model.json --cases "$cases" --requirement A1-PEER
python3 -m formal_spec_agent.lean_examples07 ../ack-new/model.json "$cases" ../ack-new/proof
```

The query includes the ordered revision, rule IDs, direct reads and writes,
timer changes, outputs, supporting requirements, invariant IDs and test hits.
Use Session.transition(id) for a copy of an individual rule. The change API
accepts replace_guard (one expression) or replace_actions (an ordered action
list). Supply the revision returned by query. This rejection test disables
the candidate rule for the first case.

```python
from formal_spec_agent.semantic import Session
from protocol_lab.ir import load
from pathlib import Path
import json

cases = json.loads((Path.home() / "Project/Formal-WiFi/ack1/cases.json").read_text())
s = Session(load("../ack-new/model.json"), cases)
patch = dict(revision=s.query()["revision"], transition="A1.candidate",
             operation="replace_guard", value=False)
failure = s.edit(patch)
assert failure["status"] == "rejected"
print(failure["counterexample"])
```

For CLI edits save the four patch keys as JSON. A successful run writes a new
DAG file, never the source. Supply a new directory for the optional Lean check.

```sh
python3 -m formal_spec_agent.semantic ../ack-new/model.json --cases "$cases" \
  --patch patch.json --output ../ack-new/revised.json --lean-out ../ack-new/recheck
```

## Scope

A session first checks every supplied successful reference trace, including
external dispatch, timer and tick steps starting at the declared initial state.
It retains an in-memory index. An action change rechecks cases that fired the
rule. A guard change rechecks all cases that visited its source state and event,
including competing rules. Replays start from the beginning of each affected
case. A new process rebuilds the baseline. No persistent proof cache is trusted.
A mismatch returns the concrete command, prestate, step and expected and actual
results. Stale edits and type errors raise exceptions. Uncovered edits and
failed checks never update the session. Direct invariant dependencies are a
review aid. All invariants are checked during execution.

The optional Lean path supports a nonempty collection of successful single
dispatch examples on timer-free 0.7 models. For each input the generated goal
checks the selected guard, all competing guards, the resulting state and
declared values, emitted messages and invariants. The Python adapter translates
the schema and supplies case data. It is not itself verified. Each run compiles
fresh modules, checks the printed axioms and records SHA-256 digests. Its
report describes finite evidence only. It gives no universal coverage claim,
no verification of unreachable guards, and no C compiler proof. For an edit,
only entries named in kernel_checked have fresh Lean checks.
