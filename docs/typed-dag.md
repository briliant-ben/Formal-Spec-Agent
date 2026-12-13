# Typed expression DAG

Protocol IR 0.6 and 0.7 keep the same JSON schema and ordered transition
semantics. The [JSON DAG codec](json-dag.md) still decodes to independent
editable trees. The compiler interns expressions in memory after validation.
The arena covers guards, ordered action operands and invariants. State,
declarations, initial values and transition order remain in the model.

```python
from protocol_lab.ir import Machine, load
from protocol_lab.typed_dag import compile_graph

model = load("examples/lean-timed07/model.json")
graph = compile_graph(model)
print(graph.occurrences, len(graph.nodes), graph.roots[0].path)
print(graph.evaluate(0, Machine(model), {"name": "go", "fields": {"$local0": 5}}))
```

Nodes are immutable and children have lower indices. Event field references
carry event identity. Local references carry rule identity. A slot reused by
another rule cannot merge their logical bindings. Booleans, integers, seq32
values and octets have distinct keys. Root paths locate each use in the
original model. Indices are meaningful within one graph only.

The Python evaluator uses lazy operand selection and caches values only during
one root evaluation. Callers supply the current event and local bindings.
Machine continues to interpret the reference tree independently. Both paths
use the same operator rules, including optional checked signed arithmetic.

The C99 library looks up inferred types from the graph. Template selection
requires separate occurrence identities at expression roots. Their children
can share storage. Optimizer-created expressions fall back to ordinary
inference. The timed Lean adapter emits one expression pool across guards,
actions and invariants. It checks each translated result kind. For 0.6,
`GraphView.from_model(model).build()` in `formal_spec_agent.lean_locals`
provides the shared view. The pinned legacy Lean adapter remains available.
Private projections use mutable dictionaries for backend compatibility.
They must stay local to the compilation. Recompile after editing a model.

## Reproduction

Start from the repository root with Python 3.12 and Lean 4.35.0 available.
The baseline directory must contain the source tree at 5b0a438. The same
driver imports each checkout in a separate process. Use fresh report paths.

```sh
system=../TCPIP-Model/model/tcpip-stack-system.json
PYTHONPATH=../phase8 python3 -P benchmarks/typed_dag.py "$system" ../before.json --baseline
PYTHONPATH=. python3 -P benchmarks/typed_dag.py "$system" ../after.json --compare ../before.json
python3 -m benchmarks.dag_values "$system"
PYTHONPATH=tests:. python3 -m unittest test_typed_dag test_lean_timed07
```

The Ubuntu run used the same 18 loaded IR 0.6 modules for each pair.
The table shows median total seconds across three pairs. Timings include
DAG construction for each new backend run. They exclude file loading,
C compilation, kernel proof checking and execution.

| Operation | 5b0a438 | c22ba93 |
| --- | ---: | ---: |
| Render C99 library source and headers | 23.4983 | 5.7501 |
| Render Lean expression definitions | 0.9850 | 0.3449 |

All 54 output hashes matched in every pair. Across modules, 381,318
expression occurrences yielded 9,306 nodes and 7,612 roots. The node count
does not measure process memory. The value comparison uses initial state and
zero or empty event values, binding locals in order. It does not simulate
state updates or imply reachability. It passed for all 7,612 roots in each
of the original and mixed stacks.

The [mixed stack](ir07.md) regenerated all 39 C and header files byte for
byte. The standard and strict builds each passed 44 NO_SYS and 45 POSIX
checks. The selected framework regression included 79 core, 20 native and
38 Lean/framework tests. The pinned endpoint check was run separately with
FSA_TCPIP_MODEL pointing to the 335-rule fixture. The results establish
regression evidence for these inputs. General translation correctness,
persistent caching and automatic extraction of reusable functions remain open.
