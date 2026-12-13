# Protocol modeling architecture

## Current compatibility boundary

Python builders produce Protocol IR. The loader materializes the ordered tree
before validation, interpretation, trace replay and generation. See the
[JSON DAG format and measurements](docs/json-dag.md). Keep the old encoding
readable and the proof scope of each Lean adapter explicit.

## Design decisions for the next IR revision

* Keep the semantic core small. Lower richer protocol declarations from a
  typed Python frontend, with source locations and requirements retained.
* Preserve range checks, overflow behavior, error paths and evaluation order
  through lowering. Reject implicit Python truth testing of symbolic values.
* Specify local let as an immutable value evaluated at the binding point,
  scoped to a single transition and absent from persistent snapshots.
  Test the IPv4 reassembly case by comparing projected persistent state,
  outputs, timers and failures against the previous model.
* Start pure helpers as nonrecursive expressions with explicit parameters.
  Lower arguments to ordered bindings and verify equivalence before optimizing.
* Keep syntax sharing independent from evaluation sharing. Any later value
  reuse requires a justification covering state writes and conditional evaluation.
* Require differential tests and explicit Lean coverage for new semantics.
  Keep protocol-specific constructs out of the semantic core. Revisit a text
  frontend and separate optimization IR after testing a second protocol family.

See [IR 0.7](docs/ir07.md) for the implemented local bindings and proof boundaries.
