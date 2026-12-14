# Protocol proof modules and unsigned fields

Use the native extension for a timer-free typed EFSM. Supply a caller-reviewed
SHA-256 of an external manifest. Both commands require a new output directory.

```sh
formal-spec-agent lean-check --protocol "$manifest" --manifest-sha256 "$pin" --workspace "$root" --lean "$lean" --out "$first"
formal-spec-agent lean-verify "$first" --protocol "$manifest" --manifest-sha256 "$pin" --workspace "$root" --lean "$lean" --out "$second"
```

The schema is fsa-lean-protocol-v1. The top-level fields are schema, files and
theorems. Each files entry is a path relative to the workspace with a sha256.
The required keys are base (typed EFSM task), proofs (restricted proof JSON),
ProtocolClaims and ProtocolProofs (trusted Lean files). Theorems is a nonempty
array of distinct simple names. ProtocolClaims imports Approved and optionally
BitFields. Declare ProtocolClaims.X as a closed proposition for each name X.
ProtocolProofs imports ProtocolClaims and can import Proofs. Export
ProtocolProofs.X with the required type. The generated audit checks the type
against the independently frozen declaration, then checks transitive axioms.
Every listed name is mandatory. Review the list and claims before accepting any
new manifest digest. A digest alone cannot establish completeness or intent.

The base task keeps its original restricted proof checker. Both additional
modules execute as trusted Lean sources. This is not a sandbox. Do not run
untrusted protocol modules. Fresh verification reconstructs base artifacts and
recompiles the extensions from pinned workspace files. Historical results
remain version-specific. Protocol proof success implies no compiler, device or
whole-protocol guarantee.

## Fixed-width authoring

formal_spec_agent.bitvec.BitVec(width, expr) wraps to 1..32 unsigned bits.
Use .value for the resulting integer HIR expression. extract(low, width)
uses an LSB-zero offset. high.concat(low) places high above low. Binary
&, |, ^ and equality require equal widths. ~ is width-limited. Logical
shifts take static nonnegative counts and return zero for counts at least
the width. No implicit signed conversion or dynamic widths. Lowering uses
ordinary IR 0.6/0.7 integer and byte expressions. Capture reusable
subexpressions in large IR 0.7 action blocks to avoid expression growth.

The Lean module BitFields exposes total in-range extraction with proof
parameters, concatenation and operations on Lean BitVec. Native protocol
checks include two byte laws. Verify each required lowering separately.
The HIR type is an authoring abstraction, not a new stored Core datatype.
