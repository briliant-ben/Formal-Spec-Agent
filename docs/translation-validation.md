# IR-to-C99 Translation Validation (`tv-frontend`, `tv-inventory`, `tv-check`)

## Why a New Production Frontend Exists Alongside `examples/lean-c-read`

The earlier `examples/lean-c-read` translation-validation unit (`formal_spec_agent/lean_c.py`) targets the compact single-expression prototype format emitted by `protocol_lab/codegen/` (one integer assignment per selected rule, fixed `runtime.c`/`harness.c` byte prefix/suffix, no state reads, arithmetic, dispatch, or rollback).

Production `c99-lib-v1` / `fsa-system-v1` modules emit structured multi-function C99 translation units with:

- Compile-time profile switches (`FSA_SYSTEM_MODULE`, `FSA_RUNTIME_SHARED`, `FSA_STRICT`, `FSA_<PFX>_CHECK_CONFLICTS`, `FSA_<PFX>_ATOMIC_ROLLBACK`, `FSA_<PFX>_CHECK_INVARIANTS`)
- Lookup tables (`event_origin`, `event_nfields`, `event_kinds`, `rule_gidx`, `rule_aidx`, `rule_to_state`, `bkt_rules`, `bkt_off`, `bkt_len`, `se_bkt`)
- Dispatch helpers (`eval_guard`, `run_action`, `eval_bucket`, `fire`, `next_due_ms`, `advance_one`, `advance`, `step_ws`, `tick_one_ws`)
- Runtime primitives in `fsa_lib_runtime.h` including proof-carrying arithmetic wrappers (`fsa_rt_{add,sub,mul}_cert`)

`tv_c_frontend.py` therefore uses **Clang's typed JSON AST dump** (`clang -std=c99 -Xclang -ast-dump=json -fsyntax-only`) directly on the delivered `.c` and `.h` files on disk, while keeping the same strict fail-closed principles: never import `codegen_lib.py`, never trust helper names, never execute untrusted C during verification, and always reject unknown callees or unmodeled syntax.

## Failure Taxonomy

| Category | Examples | Expected Behavior |
|---|---|---|
| `ir_failure` | Uncovered event (`FSA_ERR_UNCOVERED`), conflict (`FSA_ERR_CONFLICT`), invariant failure (`FSA_ERR_INVARIANT`), bad delay, non-monotonic clock (`FSA_ERR_NONMONOTONIC`) | Matches Lean `TypedMachine.Fault` / `BatchMachine.dispatch` semantics; rollback when `ATOMIC_ROLLBACK=1` |
| `api_rejection` | Null `m`/`arena`/`arena->buf`, null `saved_buf` under `ATOMIC_ROLLBACK=1`, invalid/timer event ID, wrong `nargs` | Returns `-FSA_ERR_INVALID_ARG` before mutating machine state |
| `resource_exhaustion` | Signed 64-bit overflow (`FSA_ERR_OVERFLOW`), `FSA_ERR_BYTE_CAP`, `FSA_ERR_ARENA_CAP` | Checked runtime returns error without UB; certified `*_cert` sites require Lean path-sensitive no-overflow proof |

## Trusted Computing Base (TCB) & Explicit Assumptions

1. C preprocessor (`clang -E`) and header resolution match the actual compiled object under identical `-I`/`-D`/`-U` flags.
2. Clang frontend AST dump (`clang -std=c99 -Xclang -ast-dump=json`) faithfully reflects C99 typing and semantics.
3. `tv_c_frontend.py` translates Clang JSON nodes into typed Lean ASTs without changing meaning.
4. Target C compiler code generation (GCC/Clang -> machine code) is outside C-source refinement.
5. Callers satisfy C pointer validity, non-overlapping storage (`m`, `saved_buf`, `arena`, `args`, `ev_norm`, `last_rule_out`), and exclusive single-writer access per step.
6. Runtime helpers not yet proved directly in Lean remain explicitly listed as contracted dependencies.
