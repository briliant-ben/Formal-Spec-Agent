# Timed IR 0.7 execution

Run from the repository root with Lean 4.35.0 on PATH. Use new directories
for both runs. Save the printed SHA-256 independently after the first run.

```sh
d=examples/lean-timed07
python3 -m formal_spec_agent.lean_timed07 "$d/model.json" "$d/cases.json" ../proof07
# Set PIN to the previously saved value.
python3 -m formal_spec_agent.lean_timed07 "$d/model.json" "$d/cases.json" ../fresh07 --recheck ../proof07 "$PIN"
```

The [fixture](../examples/lean-timed07) declares z before a and arms both
for time 5. Dispatch drains callbacks in deadline and timer name order.
Each guard sees the firing timer. Its actions run after removal, so the
callback can rearm itself. A local binding captures a value at its position
in the action list and expires at the end of the transition. A tick drains
all due callbacks. A timer command fires just the next one at its deadline.

Each case starts at the model initial state at time zero. For a success,
provide the complete final snapshot and ordered trace, including event fields,
intermediate snapshots, rule IDs and emitted messages. For failure, give
`{"status":"error","fault":"invariant"}` or use `conflict`, `uncovered`,
`badDelay`, `time`, `noTimer` or `timerInjection`. The next command starts
from the pre-command snapshot. The retry case deliberately fails after both
callbacks and checks that the retry observes both of them again.

## What the kernel checks

* [Timed07.lean](../formal_spec_agent/lean/Timed07.lean) defines a total
  scheduler. Each successful expiry decreases the remaining time or, at
  equal time, the number of due entries. This covers conditional actions,
  cancellation, local bindings and positive delays.
* Successful transitions and commands satisfy the invariant filter.
  A valid pre-state remains valid after commit, including rollback.
  A failed batch commits the original snapshot and an empty trace.
* The generated theorems compare observations of the unbounded semantics
  against the supplied outcomes. A structural replay assists reduction.
  Its soundness proof transfers a computed result to the total scheduler.
  The generator permits up to 512 trace entries per successful command and
  uses 513 probe steps per command, including the final deadline check.
  Exhaustion produces no certificate. Python validation runs before Lean
  and has no corresponding resource bound.
* The report records the axiom audit, source hashes and input identity.
  Rechecking verifies the pin and retained sources and rebuilds in a fresh
  directory. The Python translation remains trusted. Integers are mathematical.
  Finite checks give no universal guard coverage, proof of invariant preservation
  before filtering, or assurance about C arithmetic and memory behavior.
