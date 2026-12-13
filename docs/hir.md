# Typed authoring

Use formal_spec_agent.hir.Block with a model schema and one event. Its field
and var methods produce symbolic expressions. Use parenthesized comparisons,
&, |, ~ and condition.choose(yes, no). Python truth tests fail immediately.
A block records its actions in order. compile_model validates rules and returns
a separate action origin map with source lines and requirement metadata.

```python
from formal_spec_agent.hir import Block, pure

@pure("int", "int", result="int")
def plus(x, y):
    return x + y

block = Block(schema, "receive")
saved = block.call(plus, block.var("count"), block.field("delta"))
block.set("count", saved)
```

A helper is a symbolic expression template. Body references to state, events,
timers and locals are rejected. Calling through Block binds arguments in order,
then binds the result. Python authoring code itself runs at build time and
must be trusted. Only validated IR is accepted at the data boundary.

formal_spec_agent.layout provides UInt(1..32), Enum, Struct and Array.
Struct.declare flattens array and struct state and emits domain invariants.
Bounds apply at invariant checks. Use UInt.wrap explicitly for modulo arithmetic.
Array.unroll is a build-time expansion with a 256-element limit per dimension.
Packet defaults to bit offsets from the least significant bit of the first byte
and little-endian field values. It supports fixed sizes up to 4096 bytes and
non-overlapping fields up to 32 bits. Parse returns a readability predicate
and field expressions. Serialize returns a range predicate and a buffer with
unspecified bits zero. Guard use with these predicates. Packing operations
require adequate native arena space. Core expression depth limits still apply.

Run python3 -m benchmarks.wifi_ack1 ~/Project/Formal-WiFi/ack1 ../ack-new
from the repository root. This reuses the ACK-1 schema and requirement IDs,
rebuilds all guards and actions, checks supplied case outputs against both
interpreters and compiles and runs the classifier in C. The original project
is read only. No transmission or full Wi-Fi behavior is modeled.

## Checked register example

[The two-octet register example](../benchmarks/hir_packet.py) reads a 4-bit
index and a 12-bit value in network order. It saves the prior value, updates
one of three slots and reports their new total. Its expected replies are
written independently. Run from the checkout with fresh output directories.

```sh
d=../registers
python3 -m benchmarks.hir_packet "$d"
python3 -m formal_spec_agent.semantic "$d/model.json" --cases "$d/cases.json" \
  --origins "$d/origins.json" --requirement SUM
python3 -m formal_spec_agent.lean_timed07 "$d/model.json" "$d/cases.json" ../register-proof
PYTHONPATH=tests:. python3 -m unittest test_hir test_hir_contracts -v
```

Use one Helpers registry per authoring module. Decorate functions with
`@helpers.define("int", "int", result="int")`, pass `helpers=helpers` to
Block and call `block.call("add", a, b)`. Definitions reject duplicate
names and check the symbolic body against the declared types. The existing
`@pure` form still works. Arguments and results become ordered local bindings
at each call site. Backend function extraction remains a separate optimization.

```python
from formal_spec_agent.layout import BitField, Packet

header = Packet(2, slot=BitField(0, 4, "big"), value=BitField(4, 12, "big"))
readable, fields = header.parse(block.field("frame"))
```

Big-endian fields count from the first byte's most significant bit. Each
field specifies its own order. Physical bit overlap is rejected across
orders. A two-item tuple retains the original little-endian interpretation.
Parsing accepts an input at least as long as the layout. Add a length
equality guard when the protocol requires an exact length.

For an array of scalar slots declared under a flattened prefix,
`slots.read(block, prefix, index, default)` returns a bounds predicate and
a symbolic value. Capture the value with block.let before writing if it
should refer to the previous state. `slots.write(block, prefix, index, value)`
captures the operands, updates the selected slot and returns a bounds
predicate. An out-of-range index leaves all slots unchanged. Domain checks
on stored integers apply at the transition invariant boundary.

`block.fold(count, initial, fn)` passes an accumulator and a build-time
index to fn. `slots.fold(block, prefix, initial, fn)` passes the slot value
instead of its index. Each step captures its result in a local binding and
retains the initial accumulator type. Bounds are 1 through 256. Expansion
increases the number of actions linearly. Code generation and proof budgets
still apply.

## System interfaces

The C99 system generator checks routes and public entrypoints against loaded
event signatures before creating the output directory. Existing positional
argument lists retain their order. For fields of the same type prefer a
named mapping to avoid ambiguity. If the destination event declares raw
then size, both forms below pass the bytes first.

```json
{"args": {"size": {"from_field": "n"}, "raw": {"from_field": "data"}}}
```

```json
{"args": [{"from_field": "data"}, {"from_field": "n"}]}
```

Use `formal_spec_agent.interfaces.check_interfaces(recipe, models)` with a
module ID to validated model mapping to inspect the normalized copy. Checks
include lookup attempts, fallback routes, match fields, route literals,
timer injection and zero-argument architecture hooks. These checks concern
declared types and arity. They cannot establish that two equal-typed fields
have the intended meaning, that string IDs agree across modules, or that
every message is consumed.
