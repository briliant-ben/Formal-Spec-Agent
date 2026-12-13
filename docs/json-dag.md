# Ordered JSON DAG v1

The opt-in file encoding is independent of IR version and execution semantics.
The old tree remains the default. The CLI resolves overlays before packing,
so an archive is a complete snapshot and does not replace the original sources
or their evidence. A plain overlay may use a packed base.

```sh
python3 -m protocol_lab.json_dag pack examples/lean-typed-efsm/model.json packed.json
python3 -m protocol_lab.json_dag unpack packed.json restored.json
python3 -m unittest discover -s tests -p test_json_dag.py
```

Both commands require a fresh destination. Use protocol_lab.ir.load to consume
either form. Direct json.loads callers see the envelope and must opt in.

## Encoding and identity

The envelope contains encoding "json-dag-v1", expressions (a list), and model.
The encoder visits arrays and object members in input order, interning objects
with exactly op (string) and args (array) after processing their children.
An object containing only "$ref" is reserved for a zero-based integer index.
Pool entries can only refer to earlier entries. Roots can refer to any entry.
IDs follow first postorder occurrence using compact ASCII JSON keys for equality.
Identical ordered inputs yield identical bytes. Reordering object fields can
change the C ABI, so the encoder preserves order even when model_hash ignores it.

Decoding expands independent subtrees before ordinary IR validation. Every use
reads the current environment. Neither memoized values nor mutable aliases cross
action boundaries. Preflight rejects unreachable entries, invalid indices and
expansions over 128 levels, 100000 pool entries, 2000000 values or 64 MiB of
compact ASCII JSON. These limits apply after JSON parsing. They do not bound
the input reader or the full cost of validating a model.

Keep raw SHA-256 pins for artifact checks. Recompute pins for new artifacts
in a separate recipe or task and recheck approvals. Never substitute model_hash
for a file digest. Keep proof inputs, adapters and semantic definitions pinned.

## Reproduction on Linux

Run from the checkout with Python 3.12, GCC, size and Lean 4.35.0 on PATH.
Use fresh output directories. The TCP/IP input must be a trusted local checkout.

```sh
python3 -m benchmarks.json_dag ../TCPIP-Model/model ../run02
python3 -m benchmarks.system_dag ../TCPIP-Model/model ../run02
python3 -m benchmarks.load_dag ../TCPIP-Model/model
python3 -m benchmarks.load_dag ../run02/model
python3 -m benchmarks.lean_dag ../lean02
```

## Ubuntu reference run

Framework base 1fbbc92 with normalized event initialization cd05bd4.
TCPIP-Model 7c5d2a5a. GCC 13.3.0 on x86-64. All 18 ordered trees and model
hashes matched. Every packed model re-encoded identically.

| Metric | Original | Packed |
|---|---:|---:|
| 18 model files, bytes | 83,266,392 | 845,490 |
| Compact tree baseline, bytes | 7,461,326 | |
| Peak RSS retaining models, KiB | 159084 / 159208 | 92672 / 92628 |
| Fresh process load, seconds | 2.372 / 2.343 | 2.440 / 2.352 |
| Sum of standalone code generation, seconds | 26.53 | 26.01 |
| Typed example, 14 Lean goals, seconds | 6.965 | 6.376 |

The packed models with the compact, newly pinned recipe occupied 883033 bytes.
All standalone C outputs and all 39 composed source/header files matched byte
for byte between encodings. Compiling one copy of each identical standalone
pair with -std=c99 -Os gave aggregate GNU size text/data/bss of 284229/128/0
bytes. This is not a linked target footprint. The Lean benchmark rechecked one
typed fixture with unchanged approved source digest. It does not prove TCP/IP.
Timings are observations on a shared machine and do not establish a speedup.
