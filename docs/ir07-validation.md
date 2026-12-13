# IR 0.7 pilot validation on Ubuntu

Code under test was 4b94cd19b523eb20c9223922aedbe9a4606b8c0e on x86-64,
with Python 3.12.3, GCC 13.3.0 and Lean 4.35.0. The working directory was
~/Project/formal-ir/Formal-Spec-Agent. All referenced logs reside one level
above the framework checkout. The models in TCPIP-Model were left intact.

## Framework

A clean git archive ran the following selection. The first run on the frozen
tree passed 99 tests and skipped one missing legacy fixture (verified07.log).
The skipped test passed separately (legacy07.log) with the pre-removal fixture
from TCPIP-Model c9e6557f5cc3a052b19b8cf6d4def99a146e5c86. The test compares
157 transitions on 24 paths and checks fast and strict decisions. This is a
selection of 100 tests, not every repository suite.

```sh
export PATH="$HOME/protocol-flow/toolchains/lean-4.35.0-linux/bin:$PATH"
export FSA_TCPIP_REGRESSION_DIR="$PWD/../legacy-c9e6557f"
PYTHONPATH=tests:. python3 -m unittest test_extraction test_no_z3 test_native_text \
  test_timer_trace_replay test_rational_clock test_timed_cell test_typed_observations \
  test_system_codegen test_json_dag test_semantic test_hir test_locals07 \
  test_lean_locals07 test_lean_examples07 test_lean_typed_contracts test_codegen_lib \
  test_codegen_sharing test_framework -v
```

## TCP/IP

The input stack is from 7c5d2a5a008867d8cbf0cd6273f503554f2eece9.
See [IR 0.7](ir07.md) for the migration and build commands.

* pilot03.log records projected interpreter comparisons on 11/11 IPv4 and
  12/12 IPv6 reassembly transitions with an injected idle timer, plus all 24
  native fragment permutations for each version. The TCP pilot keeps the
  invariant-observed _rtx_off. All three generated modules compiled with
  -Wall -Wextra -Werror -Os.
* stack07/model holds 15 unchanged 0.6 modules and 3 promoted 0.7 modules,
  encoded as DAGs with checked file hashes. stack-check07/test.log records
  44 NO_SYS and 45 POSIX checks in each of fast and strict builds. Standard
  generated text was 229003 bytes and the system RAM probe gave 380264 bytes.
  The build also compiled the FreeRTOS port against stubs.
* stack-check07/asan.log records 45 strict POSIX suite checks under AddressSanitizer
  and UndefinedBehaviorSanitizer. No diagnostic was reported.

## Wi-Fi and agent editing

The ACK-1 folder from ~/Project/Formal-WiFi supplied the schema, requirement
metadata and 30 independent example expectations. See [HIR](hir.md) and
[agent edits](semantic.md) for commands and coverage limits.

* ack07/model.json and ack07/sources.json contain the new classifier and map.
  The previous model, new interpreter and generated C all matched 30 examples.
  ack07/proof/report.json records 30 Lean goals checked against those inputs.
* ack07/wrong.json records the rejected guard edit and base counterexample.
  ack07/patch.json replaced a constant address offset 10 by 4 + 6.
  ack07/patch-result.json records 7 replays, 23 unaffected traces and 7 fresh
  Lean goals. The revised file is ack07/accepted.json. The report is under
  ack07/patch-lean. Both proof reports were checked against their ordered
  model digests and every recorded Lean source digest.

Finite observations, kernel-checked local properties and resource checks
are separate results. They do not prove all TCP/IP or Wi-Fi executions.
