"""Re-author the offline Formal-WiFi ACK-1 classifier from its schema and spec."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

from formal_spec_agent.hir import Block, compile_model, pure
from formal_spec_agent.layout import Packet, octet_bits
from formal_spec_agent.codegen_lib import generate_lib
from protocol_lab.ir import Machine, load
from protocol_lab.json_dag import compact, encode


@pure("bytes", result="bytes")
def address2(header):
    return header.slice(10, 6)


def author(original):
    schema = deepcopy(original)
    metadata = {r["id"]: r["requirements"] for r in schema.pop("transitions")}
    schema.update(ir_version="0.7", scope=dict(terminal_states=[], excluded=[]))
    inputs = Block(schema, "rx.header")
    header, local = inputs.field("header"), inputs.field("local")
    readable, bits = Packet(24, first=(0, 8), direction=(8, 2), more=(10, 1),
                            group=(32, 1), special=(80, 1), fragment=(176, 4)).parse(header)
    config = (local.length() == 6) & (octet_bits(local.at(0), 0, 1) == 0)
    downlink = (bits["first"] == 8) & (bits["direction"] == 2)
    valid = config & (header.length() >= 2) & (~downlink | readable)
    eligible = (downlink & (bits["more"] == 0) & (bits["fragment"] == 0)
                & (bits["special"] == 0))
    group = bits["group"] == 1
    own = header.slice(4, 6) == local
    conditions = dict(invalid=~valid, outside=valid & ~eligible, group=valid & eligible & group,
                      other=valid & eligible & ~group & ~own, candidate=valid & eligible & ~group & own)
    rules = []
    for message, guard in conditions.items():
        block = Block(schema, "rx.header")
        fields = dict(epoch=block.field("epoch"), rxId=block.field("rxId"))
        if message == "candidate":
            fields["peer"] = block.call(address2, header)
        block.emit(message, **fields)
        rid = "A1." + message
        rules.append((block, block.rule(rid, "READY", "READY", guard, metadata[rid])))
    return compile_model(schema, rules)


def check(model, case):
    machine = Machine(model)
    for step in case["steps"]:
        machine.dispatch(step["event"], step["fields"], step["at_ms"])
        record = machine.trace[-1]
        actual = dict(rule=record["transition"], event=record["event"], at_ms=record["time_ms"],
                      after=dict(record["after"], now_ms=machine.now_ms), emitted=record["emitted"])
        if dict(status="ok", after=actual["after"], trace=[actual]) != step["expected"]:
            raise AssertionError((case["id"], actual))


def native(root, model, cases):
    lib = root / "lib"
    generate_lib(root / "model.json", lib, prefix="ack")
    lines = ["""#include "ack.h"
#include <assert.h>
#include <string.h>
static int seen, msg;
static uint32_t epoch, rxid;
static uint8_t peer[6];
static void recv_msg(void *ctx, int id, const fsa_val_t *v, int count) {
    (void)ctx;
    assert(id == msg && count == (msg == ACK_MSG_CANDIDATE ? 3 : 2));
    assert(v[0].i64 == epoch && v[1].i64 == rxid);
    if (count == 3) assert(v[2].bytes.len == 6 && !memcmp(v[2].bytes.ptr, peer, 6));
    seen++;
}
int main(void) {"""]
    for case in cases:
        for step in case["steps"]:
            f = step["fields"]
            e, = step["expected"]["trace"][0]["emitted"]
            lines.append("{ ack_machine_t m; assert(ack_init(&m) == FSA_OK); seen = 0;")
            lines.append(f'msg={list(model["messages"]).index(e["message"])};')
            lines.append(f'epoch={e["fields"]["epoch"]}U; rxid={e["fields"]["rxId"]}U;')
            for key in ("header", "local"):
                lines.append("uint8_t " + key + "[]={" + ",".join(map(str, f[key] or [0])) + "};")
            for i, b in enumerate(e["fields"].get("peer", [])):
                lines.append(f"peer[{i}]={b};")
            lines.append(f'fsa_val_t args[]={{fsa_val_seq32({f["epoch"]}U), fsa_val_seq32({f["rxId"]}U),'
                         f'fsa_val_bytes(local,{len(f["local"])}),fsa_val_bytes(header,{len(f["header"])})}};')
            lines.append("assert(ack_step(&m,0,0,args,4,recv_msg,NULL,NULL)==FSA_OK && seen==1); }")
    lines.append("return 0; }")
    (lib / "cases.c").write_text("\n".join(lines))
    subprocess.run(["cc", "-std=c99", "-Os", "-Wall", "-Wextra", "-Werror",
                    "ack.c", "cases.c", "-o", "cases"], cwd=lib, check=True)
    subprocess.run(["./cases"], cwd=lib, check=True)


def main(source, out):
    original = load(source / "model.json")
    cases = json.loads((source / "cases.json").read_text())
    model, origins = author(original)
    out.mkdir()
    (out / "model.json").write_text(compact(encode(model)))
    (out / "sources.json").write_text(json.dumps(origins, indent=2))
    model = load(out / "model.json")
    for case in cases:
        check(original, case)
        check(model, case)
    print(len(cases), "original and HIR cases passed", flush=True)
    native(out, model, cases)
    print(len(cases), "C cases passed")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
