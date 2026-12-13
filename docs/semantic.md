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

A session first checks every supplied reference sequence, including
external dispatch, timer and tick steps starting at the declared initial state.
It retains an in-memory index. An action change rechecks cases that fired the
rule. A guard change rechecks all cases that visited its source state and event,
including competing rules. Replays start from the beginning of each affected
case. A new process rebuilds the baseline. No persistent proof cache is trusted.
A mismatch returns the concrete command, prestate, step and expected and actual
results. Stale edits and type errors raise exceptions. Uncovered edits and
failed checks never update the session. Direct invariant dependencies are a
review aid. All invariants are checked during execution.

Failed batches discard their partial trace. Every edit therefore replays all
cases containing an expected error. Only successful transitions supply coverage
for accepting an edit. A case with an unexpected outcome rejects the edit even
if the changed rule lacks coverage.

The optional Lean path uses [timed sequence checks](lean-timed07.md) for IR 0.7.
Only entries named in `kernel_checked` have fresh Lean checks. The smaller
`lean_examples07` command above remains available for timer-free single dispatch.

## Finding the source of a rejected edit

Pass the source map returned by `compile_model` as `origins=` to Session,
or use `--origins origins.json` on the command line. Maps include the ordered
model digest, rule and action locations, helper definitions, fold iterations
and requirement metadata. A stale map is rejected. The digest associates a
map with a model revision. Source locations are author-supplied metadata.

`session.query(requirement="SUM")` lists expression root paths and their
source sites. Query a shared expression with `session.query(node=i)` or
`--node i` to list every enclosing root in the same revision. The index
includes invariant expressions. Node IDs are local to one compilation.

If an edit fails replay, `counterexample.baseline` gives the original rule,
requirement records and changed positions. Read these alongside the expected
and actual observations. Positions refer to the pre-edit list. An appended
action has no prior location. A positional diff can mark multiple shifted
actions and does not infer a unique cause. A successful revision change
invalidates the old map. Rebuild the map from the revised authoring source.

## Low-cost edit feedback

Use the existing case index to preview a patch or to show one concrete
difference. With the model and case files from the [register example](hir.md),
supply a patch with the revision returned by the query command.

```sh
python3 -m formal_spec_agent.semantic "$d/model.json" --cases "$d/cases.json" --patch patch.json --impact
python3 -m formal_spec_agent.semantic "$d/model.json" --cases "$d/cases.json" --patch patch.json --origins "$d/origins.json" --brief
```

Session.impact(patch) validates the candidate and reports the planned cases.
An executed rule selects its action tests. A changed guard selects every
visited sibling context. A case with a discarded trace is always included
for rollback safety. Rollback alone cannot establish coverage. Reused cases
refer to the in-memory baseline only. A fresh CLI process still checks the
baseline, so reuse one Session for repeated edits. Preview skips candidate
execution and Lean. An ordinary edit stops at the first failing case.

The optional brief display prefers the first differing transition over the
final snapshot. Byte offsets and step indices start at zero. Length and
presence differences carry a comparison label. Hints are diagnostic leads.
The default output retains the entire counterexample. Use brief(report)
for the same compact view from Python. An unsuccessful edit or a failed
verification leaves the session unchanged.
