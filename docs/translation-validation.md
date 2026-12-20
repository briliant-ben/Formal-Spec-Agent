# IR-to-C99 Translation Validation (`tv-frontend`, `tv-inventory`, `tv-check`)

## Why a New Production Frontend Exists Alongside `examples/lean-c-read`

The earlier `examples/lean-c-read` translation-validation unit (`formal_spec_agent/lean_c.py`) targets the compact single-expression prototype format emitted by `protocol_lab/codegen/` (one integer assignment per selected rule, fixed `runtime.c`/`harness.c` byte prefix/suffix, no state reads, arithmetic, dispatch, or rollback).

Production `c99-lib-v1` / `fsa-system-v1` modules emit structured multi-function C99 translation units with:

- Compile-time profile switches (`FSA_SYSTEM_MODULE`, `FSA_RUNTIME_SHARED`, `FSA_STRICT`, `FSA_<PFX>_CHECK_CONFLICTS`, `FSA_<PFX>_ATOMIC_ROLLBACK`, `FSA_<PFX>_CHECK_INVARIANTS`)
- Lookup tables (`event_origin`, `event_nfields`, `event_kinds`, `rule_gidx`, `rule_aidx`, `rule_to_state`, `bkt_rules`, `bkt_off`, `bkt_len`, `se_bkt`)
- Dispatch helpers (`eval_guard`, `run_action`, `eval_bucket`, `fire`, `next_due_ms`, `advance_one`, `advance`, `step_ws`, `tick_one_ws`)
- Runtime primitives in `fsa_lib_runtime.h` including proof-carrying arithmetic wrappers (`fsa_rt_{add,sub,mul}_cert`)

`tv_c_frontend.py` therefore uses **Clang's typed JSON AST dump** (`clang -std=c99 -Xclang -ast-dump=json -fsyntax-only`) directly on the delivered `.c` and `.h` files on disk, while keeping the same strict fail-closed principles: never import `codegen_lib.py`, never trust helper names, never execute untrusted C during verification, and always reject unknown callees or unmodeled syntax.

## M1 / M2 Verification Scope (`tv-check`, `fsa-tv-check-v1`)

For timer-free scalar `c99-lib-v1` EFSM modules (both `system-fast` and `system-strict` build configurations), `tv-check` independently parses the delivered C source and included `fsa_lib_runtime.h`, reifies them into a fresh Lean 4.35.0 project (`TVRuntime.lean`, `TVCore.lean`, `Approved.lean`, `CArtifact.lean`, `TVProof.lean`, `TVAudit.lean`), audits zero `sorry` / zero custom `axiom` / standard axioms only (`{propext, Classical.choice, Quot.sound}` or none), and proves:

| Theorem | Obligation Proved in Lean 4.35.0 |
|---|---|
| `init_refines_{fast,strict}` | Successful `init` establishes `StateRel` and `Admitted` |
| `next_due_ms_refines_{fast,strict}` | `next_due_ms` returns `-1` for timer-free modules |
| `tick_one_ws_refines_{fast,strict}` | Time progression and non-monotonic clock rejection (`-FSA_ERR_NONMONOTONIC`) |
| `step_ws_api_reject_{fast,strict}` | Invalid event IDs and non-zero `nargs` return `-FSA_ERR_INVALID_ARG` without mutating state |
| `step_ws_nonmono_{fast,strict}` | Clock regression in `step_ws` returns `-FSA_ERR_NONMONOTONIC` without mutating state |
| `step_ws_refines_{fast,strict}` | Single-step refinement against `BatchMachine.dispatch` / `tick`, preserving `StateRel` and `Admitted` (or exact uncovered error handling) |
| `multi_step_trace_refines_{fast,strict}` | Induction from single-step refinement over finite valid monotonic event traces |
| `bounds_cert_claim_<i>_<slot>` | Each referenced variable range `[lo, hi]` from `bounds-cert.json` is implied by `Admitted` IR invariants |
| `cert_site_<i>_safe` / `cert_site_<i>_r<ri>_safe` | At every `fsa_rt_{add,sub}_cert` call site (using post-assignment state after preceding statements in the same action, for every rule referencing that action), operands and result stay within signed 64-bit bounds and fast/strict semantics agree |
| `strict_fast_obs_equiv` | On the common defined input domain, `system-fast` and `system-strict` produce identical observable outputs and post-states |

### Evidence Buckets & Runtime Contract Boundary

Every `tv-report.json` separates evidence honestly into:

- `lean_proved` (and `lean_proved_cert_sites`): theorems and `*_cert` call sites verified by Lean 4.35.0 with `#print axioms` audit.
- `external_tool_proved`: `0` until an external C verifier (CBMC / Frama-C) is executed and recorded.
- `bounded`: `0` for Lean-proved scalar theorems.
- `contract_dependent`: runtime helpers extracted from `fsa_lib_runtime.h` (`fsa_arena_rewind`, `fsa_rt_add`, `fsa_rt_sub`, `fsa_rt_add_cert`, `fsa_rt_sub_cert`, `fsa_add`, `fsa_sub`, `fsa_mul`, `fsa_norm_event_args`, `fsa_rt_ovf_slow`), verified by Clang AST provenance and modeled as Lean contracts, **not** yet independently discharged in CBMC/Frama-C.
- `unsupported`, `failed`, `not_run`: reported separately; denominators in `tv-inventory` come strictly from frozen IR inputs.

### Failure Taxonomy

| Category | Examples | Expected Behavior |
|---|---|---|
| `ir_failure` | Uncovered event (`FSA_ERR_UNCOVERED`), conflict (`FSA_ERR_CONFLICT`), invariant failure (`FSA_ERR_INVARIANT`), bad delay, non-monotonic clock (`FSA_ERR_NONMONOTONIC`) | Matches Lean `TypedMachine.Fault` / `BatchMachine.dispatch` semantics; rollback when `ATOMIC_ROLLBACK=1` (verified on synthetic overflow model in `test_tv_m1.py`) |
| `api_rejection` | Null `m`/`arena`/`arena->buf`, null `saved_buf` under `ATOMIC_ROLLBACK=1`, invalid/timer event ID, wrong `nargs` | Returns `-FSA_ERR_INVALID_ARG` before mutating machine state |
| `resource_exhaustion` | Signed 64-bit overflow (`FSA_ERR_OVERFLOW`), `FSA_ERR_BYTE_CAP`, `FSA_ERR_ARENA_CAP` | Checked runtime returns error without UB; certified `*_cert` sites require Lean path-sensitive no-overflow proof |

## Current Boundaries (Not Yet Covered in M1/M2)

- Bytes/buffers (`slice`, `concat`, `bvar_append`, pack/unpack), timers, `emit` callbacks, and TCP sequence arithmetic (M3).
- Full system routing, ring-buffer FIFO, and composition of `tcpip_stack.c` (M4).
- External memory-safety discharge of `fsa_lib_runtime.h` via CBMC or Frama-C.
- Hand-written host/socket/OS port code, concurrent callers, RTL, and target compiler machine code.

## Trusted Computing Base (TCB) & Explicit Assumptions

1. C preprocessor (`clang -E`) and header resolution match the actual compiled object under identical `-I`/`-D`/`-U` flags.
2. Clang frontend AST dump (`clang -std=c99 -Xclang -ast-dump=json`) faithfully reflects C99 typing and semantics.
3. `tv_c_frontend.py` translates Clang JSON nodes into typed Lean ASTs without changing meaning.
4. Target C compiler code generation (GCC/Clang -> machine code) is outside C-source refinement.
5. Callers satisfy C pointer validity, non-overlapping storage (`m`, `saved_buf`, `arena`, `args`, `ev_norm`, `last_rule_out`), and exclusive single-writer access per step.
6. Runtime helpers in `fsa_lib_runtime.h` not yet discharged directly in Lean or CBMC/Frama-C remain explicitly listed as contracted dependencies.
