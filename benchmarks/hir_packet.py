"""An independently specified two-octet register update, with a reply and a total."""
import json
from pathlib import Path
import sys

from formal_spec_agent.hir import Block, Helpers, compile_model
from formal_spec_agent.layout import Array, BitField, Packet, Struct, UInt
from formal_spec_agent.semantic import Session
from protocol_lab.json_dag import encode


def build():
    schema = dict(ir_version="0.7", protocol="registers", semantics="flat-efsm-atomic-ordered-v1",
                  scope=dict(terminal_states=[], excluded=[]), states=["ready"], initial_state="ready",
                  requirements={"SET": dict(source="registers §1", interpretation="Replace an indexed value"),
                                "SUM": dict(source="registers §2", interpretation="Report new total and prior value")},
                  variables={}, events=dict(update=dict(origin="application", fields=dict(frame="bytes"))),
                  messages=dict(reply=dict(fields=dict(total="int", previous="bytes"))),
                  timers={}, invariants=[])
    slots = Array(UInt(12), 3)
    Struct(slots=slots).declare(schema, "bank", dict(slots=[1, 2, 3]), ["SET"])
    wire = Packet(2, slot=BitField(0, 4, "big"), value=BitField(4, 12, "big"))
    helpers = Helpers()

    @helpers.define("int", "int", result="int")
    def add(a, b):
        return a + b

    block = Block(schema, "update", helpers=helpers)
    readable, fields = wire.parse(block.field("frame"))
    valid, prior = slots.read(block, "bank.slots", fields["slot"], 0)
    previous = block.let("old", prior)
    slots.write(block, "bank.slots", fields["slot"], fields["value"])
    total = slots.fold(block, "bank.slots", 0, lambda acc, v: block.call("add", acc, v))
    fits, response = wire.serialize(slot=fields["slot"], value=previous)
    block.emit("reply", total=total, previous=fits.choose(response, b""))
    rule = block.rule("write", "ready", "ready", readable & valid, ["SET", "SUM"])
    return compile_model(schema, [(block, rule)])


def cases():
    def snapshot(values, t):
        return dict(state="ready", variables={f"bank.slots.{i}": v for i, v in enumerate(values)},
                    now_ms=t, timers={})

    def update(t, frame, after=None, previous=None):
        fields = dict(frame=frame)
        result = dict(status="error", fault="uncovered")
        if after is not None:
            state = snapshot(after, t)
            msg = dict(message="reply", fields=dict(total=sum(after), previous=previous))
            row = dict(rule="write", event=dict(name="update", fields=fields), at_ms=t,
                       after=state, emitted=[msg])
            result = dict(status="ok", after=state, trace=[row])
        return dict(kind="dispatch", event="update", fields=fields, at_ms=t, expected=result)

    return [dict(id="replace", initial=snapshot([1, 2, 3], 0),
                 steps=[update(1, [0x1a, 0xbc], [1, 2748, 3], [0x10, 2]),
                        update(2, [0x30, 1]), update(3, [0x10]),
                        update(4, [0x10, 0], [1, 0, 3], [0x1a, 0xbc])])]


if __name__ == "__main__":
    out = Path(sys.argv[1])
    model, origins = build()
    Session(model, cases(), origins=origins)
    out.mkdir()
    for name, value in [("model", encode(model)), ("origins", origins), ("cases", cases())]:
        (out / (name + ".json")).write_text(json.dumps(value, indent=2) + "\n")
