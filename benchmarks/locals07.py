"""Migrate scratch writes and compare ordered traces with local state projected out."""
from itertools import permutations
from pathlib import Path
import json
import sys
import subprocess

from formal_spec_agent.codegen_lib import generate_lib
from protocol_lab.ir import Machine, ModelError, load
from protocol_lab.json_dag import compact, encode
from protocol_lab.promote import promote


def projected(snapshot, names):
    return dict(snapshot, variables={k: v for k, v in snapshot["variables"].items() if k not in names})


def step(pair, names, method, *args):
    errors = []
    for m in pair:
        try:
            getattr(m, method)(*args)
            errors.append(None)
        except ModelError as error:
            errors.append((type(error), str(error)))
    old, new = pair
    if (errors[0] != errors[1] or projected(old.snapshot(), names) != new.snapshot()
            or old.now_ms != new.now_ms or len(old.trace) != len(new.trace)):
        raise AssertionError((args, errors))
    if old.trace:
        record = dict(old.trace[-1])
        for key in ("before", "after"):
            record[key] = projected(record[key], names)
        if record != new.trace[-1]:
            raise AssertionError(args)
    return errors[0]


def replay(old, new):
    names = {"_hit"}
    ipv6 = "reass6.frag" in old["events"]
    prefix = "reass6" if ipv6 else "reass"
    observed = set()
    for order in [*permutations(range(4)), (0,), (1,), (0, 0), (1, 1), (-1,), (0, -1)]:
        pair = Machine(old), Machine(new)
        for index in order:
            fields = dict(src_ip=[1, 2, 3, 4], dst_ip=[5, 6, 7, 8], ip_id=3, proto=17,
                          frag_off=index * 8, mf=index != 3, hdr=[69]*40, payload=[index + 1] * 8)
            if ipv6:
                fields.update(frag_id=fields.pop("ip_id"), next_hdr=fields.pop("proto"),
                              src_ip=[1]*16, dst_ip=[2]*16)
            for event, value in ((prefix + ".frag", fields), (prefix + ".check", {})):
                error = step(pair, names, "dispatch", event, value)
                if error:
                    raise AssertionError(error)
        if len(order) == 4:
            payloads = [m["fields"]["payload"] for r in pair[1].trace
                        for m in r["emitted"] if m["message"] == "reassembled"]
            if payloads != [[n for n in range(1, 5) for _ in range(8)]]:
                raise AssertionError((order, payloads))
        if step(pair, names, "tick", 5001):
            raise AssertionError(order)
        if not step(pair, names, "dispatch", prefix + ".frag", {}):
            raise AssertionError("Invalid input accepted")
        observed.update(r["transition"] for r in pair[1].trace)
    if ipv6:
        fields.update(frag_off=0, mf=False)
        if step(pair, names, "dispatch", "reass6.frag", fields):
            raise AssertionError("Atomic IPv6 fragment")
        observed.add(pair[1].trace[-1]["transition"])
    # Exercise the defensive idle expiry rule from an injected timer snapshot.
    pair = Machine(old), Machine(new)
    for machine in pair:
        machine.timers[next(iter(old["timers"]))] = 1
    if step(pair, names, "tick", 1):
        raise AssertionError("Idle expiry")
    observed.add(pair[1].trace[-1]["transition"])
    if observed != {r["id"] for r in old["transitions"]}:
        raise AssertionError(observed)
    print(prefix, "covered", len(observed), "of", len(old["transitions"]), sorted(observed), flush=True)


def main(base, out):
    out.mkdir()
    for name in ("ipv4_reass", "ipv6_reass", "tcp_connection"):
        old = load(base / "stack" / (name + ".json"))
        selected = ["_ca_bump", "_rx_hit", "_tx_acked"] if name == "tcp_connection" else ["_hit"]
        new = promote(old, selected)
        path = out / (name + ".json")
        path.write_text(compact(encode(new)))
        new = load(path)
        print(name, selected, "locals", sum("let" in a for r in new["transitions"] for a in r["actions"]), flush=True)
        if name.endswith("_reass"):
            replay(old, new)
        recipe = json.loads((base / "tcpip-stack-system.json").read_text())["modules"][name]
        generate_lib(path, out / name, prefix=name, byte_cap=recipe["byte_cap"],
                     arena_cap=recipe["arena_cap"], byte_var_caps=recipe.get("byte_var_caps"))
        subprocess.run(["cc", "-std=c99", "-Wall", "-Wextra", "-Werror", "-Os", "-c",
                        str(out / name / (name + ".c")), "-o", str(out / (name + ".o"))], check=True)


        if name.endswith("_reass"):
            flags = ["-DIPV6"] if name.startswith("ipv6") else []
            exe = out / name / "native"
            subprocess.run(["cc", "-std=c99", "-Os", "-Wall", "-Wextra", "-Werror", *flags,
                            "-I", str(out / name), str(Path(__file__).with_name("reassembly07.c")),
                            str(out / (name + ".o")), "-o", str(exe)], check=True)
            subprocess.run([str(exe)], check=True)
            print(name, "24 native permutations passed", flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
