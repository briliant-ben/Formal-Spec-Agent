# Ordered IR 0.7 conformance profiles

The normative value domain uses mathematical integers. The library has a
bounded execution domain. Model checking and native execution must declare
which domain was checked. The IR version and DAG encoding are independent.

## Probe a model

```sh
python3 -m formal_spec_agent.capabilities examples/lean-typed-efsm/model.json
python3 -m formal_spec_agent.capabilities ../phase6/sample.json --cases ../phase6/cases.json
```

The second command uses the Ubuntu audit fixture. Each row reports the exact
probe performed. Accepted means the named admission or generation step passed.
It makes no statement about the proof or compiler result. In particular the
0.7 Lean action adapter accepts ordered local actions, including timer actions.
The lean-examples07 gate checks single external dispatches without timers.
The [lean-timed07 gate](lean-timed07.md) handles finite command sequences.
The separate legacy line interface rejects IR 0.7. A missing cases file is
reported as needs_cases for otherwise eligible examples.

## Arithmetic and branching

* Python Machine(model) and TypedIR.eval use mathematical integers.
* Machine(model, checked_i64=True) raises IntegerOverflow on out-of-domain
  initial state, integer input, evaluated integer results, time or timer due
  dates. The interval includes both -2^63 and 2^63-1. Dispatch and timer
  failures discard tentative state, time and trace. This profile does not
  emulate byte storage, timer fuel, dynamic text pools or C integer literal
  admission. Native compilation may reject even an unused oversized literal.
* Lean CheckedInt.safe follows demanded typed expression nodes. CheckedInt.checked
  returns none on a range violation. The success theorem relates successful
  evaluation to TypedIR.eval. CheckedInt covers expressions only. Ordinary
  example certificates retain mathematical semantics.
* Boolean and, or, implies and conditional ite demand the left operand or
  condition first. A skipped branch has no range obligation during execution.
  All branches must still type-check. Local let binds once at its action
  position. A dead binding still evaluates its right-hand side.
* Seq32 addition is modular even if the mathematical sum exceeds signed 64
  bits. Packing takes the low 8, 16 or 32 bits, including for negative inputs.
  A signed add before packing remains a signed add and may overflow.

## Native execution and callbacks

Use the strict build for comparison. Fast defaults may disable conflict,
invariant and rollback checks. When ATOMIC_ROLLBACK is enabled and a timer
is due, 0.7 library step/tick with a non-null callback first executes against
a discard callback with the same materialization requirements. The entry
state is restored before real delivery. A failed preflight produces no user
callbacks. A successful preflight executes the batch twice. Single-timer
tick_one is a separate operation. IR 0.6 retains its previous callback contract.

Callbacks must not reenter or mutate the executing machine, its scratch space
or its input buffers. Use distinct workspace and saved state. Copy borrowed
payloads during the callback if they need to outlive it. The rollback guarantee
applies to machine state and dispatch notifications, not to arbitrary user
effects or restoration of scratch bytes. For equal deadlines the lowest
timer name fires first. Guard selection sees the expiring timer, then the
timer is removed before actions. Bindings cease to exist after each firing.

## Evidence

The 0.7 example report includes proof_input_sha256. Keep this pin independently
of the output directory. It binds ordered model and case digests, semantics,
adapter and Lean module hashes, the generated goal file, invocation flags,
version strings and executable hashes. It does not hash every system library
or provide a hermetic build. Retained report checks are followed by a fresh
kernel run. No proof reuse is inferred from a matching file digest.

```python
from formal_spec_agent.lean_examples07 import recheck
report = recheck(model, cases, previous_directory, new_directory, trusted_pin)
```

The standalone C generation manifest keeps raw file digests and the historical
sorted model hash. Its generation_input_sha256 also accounts for field order,
generator dependencies and options. It describes source generation. The
caller still needs to bind the actual config header, compiler, flags and
binary separately for a specific build. The aggregate system recipe has its
own manifest. Existing frozen Lean tasks keep their original approval rules.

## Standalone audited object

For a strict C99 object use the optional audit driver. It takes a model and
a fresh output directory. The Ubuntu example below uses a two-timer fixture.
Retain the printed receipt pin separately from the build directory.

```sh
pin=$(python3 -m formal_spec_agent.audit_build ../phase6/scheduled.json ../new-build)
python3 -m formal_spec_agent.audit_build ../phase6/scheduled.json ../new-build --recheck "$pin"
```

Use --cc for a trusted C compiler, --config for a trusted header or --fast to
select the fast profile. Supply the same options when rechecking. The receipt
binds generator inputs, generated artifacts, configuration digest, compiler
driver binary/version/target, flags, process environment, preprocessed
translation unit and object. The actual translation unit is compiled from
audited.i, so nested headers affecting compilation are reflected in the pin.
Rechecking validates retained artifacts and compares a fresh build. This
records the compiler driver, not every dynamically loaded library, subordinate
compiler process or linker. It is a standalone object check, not a whole-system
binary certificate. Compiler options and custom config may alter safety checks.

## Ubuntu validation

The fixture and logs live in ~/Project/formal-ir/phase6. The two original
divergences are in ../sem-before.log relative to the checkout. Run the
following from the checkout with the pinned Lean on PATH.

```sh
export PYTHONPATH=tests:.
export FSA_TCPIP_REGRESSION_DIR="$PWD/../legacy-c9e6557f"
python3 -m unittest test_extraction test_no_z3 test_native_text test_timer_trace_replay \
  test_rational_clock test_timed_cell test_typed_observations test_system_codegen \
  test_json_dag test_semantic test_hir test_locals07 test_semantics07 test_capabilities07
python3 -m unittest test_lean_locals07 test_lean_examples07 test_lean_typed_contracts \
  test_arithmetic07 test_framework
python3 -m unittest test_codegen_lib test_codegen_sharing
python3 -m unittest test_audit_build
```

The frozen dc3c012 checkout passed 71 core, 18 Lean/framework/arithmetic and
20 code generation tests. The standalone audit driver subsequently passed two
additional tests. These are selected regression modules. The mixed regression
fixture used the C emitter from 93781d1. The later generation manifest changes
do not change emitted source. Both normal and strict builds passed 44 NO_SYS
and 45 POSIX cases each. The sanitized strict POSIX run passed all 45 cases.
Generated text measured 229048 bytes and the system RAM probe 380264 bytes.
The RAM probe does not quantify preflight latency or peak stack use.
