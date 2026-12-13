"""Semantic model queries and transactional edits checked against replay cases."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path

from protocol_lab.ir import Conflict, Uncovered, Machine, ModelError, load, validate
from protocol_lab.json_dag import compact, encode
from protocol_lab.typed_dag import compile_graph


def digest(model):
    # Retain positional ABI order, unlike the historical sorted model hash.
    return sha256(compact(model).encode()).hexdigest()


def reads(expr):
    if type(expr) is not dict:
        return set()
    if "var" in expr:
        return {expr["var"]}
    return {n for e in expr.get("args", []) for n in reads(e)}


def dependencies(rule):
    inputs, writes, outputs, timers = reads(rule["guard"]), set(), set(), set()
    for action in rule["actions"]:
        kind, p = next(iter(action.items()))
        if kind == "cancel":
            timers.add(p)
            continue
        if kind == "set":
            writes.add(p["var"])
        if "message" in p:
            outputs.add(p["message"])
        if "timer" in p:
            timers.add(p["timer"])
        for key in ("when", "value", "delay_ms"):
            inputs.update(reads(p.get(key)))
        for e in p.get("fields", {}).values():
            inputs.update(reads(e))
    return dict(reads=sorted(inputs), writes=sorted(writes), emits=sorted(outputs),
                timers=sorted(timers), requirements=rule["requirements"])


def _snapshot(m):
    return dict(m.snapshot(), now_ms=m.now_ms)


def _fault(error):
    if isinstance(error, Conflict):
        return "conflict"
    if isinstance(error, Uncovered):
        return "uncovered"
    if str(error).startswith("Invariant failed: "):
        return "invariant"
    return {"Timer duration must be positive": "badDelay",
            "No active timer": "noTimer",
            "Timer events cannot be injected": "timerInjection",
            "Must fire the next timer at its exact deadline": "time",
            "Time must be monotonic integer milliseconds": "time"}.get(str(error))


def _check_case(model, case):
    m = Machine(model)
    if compact_sorted(_snapshot(m)) != compact_sorted(case["initial"]) or not case["steps"]:
        raise ValueError("Expected a nonempty case starting from the model initial state")
    hits, contexts = set(), set()
    for index, step in enumerate(case["steps"]):
        before, start = _snapshot(m), len(m.trace)
        expected = step["expected"]
        try:
            if step["kind"] == "dispatch":
                m.dispatch(step["event"], step["fields"], step["at_ms"])
            elif step["kind"] == "timer":
                m.step_timer(step["at_ms"])
            elif step["kind"] == "tick":
                m.tick(step["at_ms"])
            else:
                raise ValueError("Unsupported case operation")
            trace = []
            for row in m.trace[start:]:
                hits.add(row["transition"])
                contexts.add((row["before"]["state"], row["event"]["name"]))
                trace.append(dict(rule=row["transition"], event=row["event"], at_ms=row["time_ms"],
                                  after=dict(row["after"], now_ms=row["time_ms"]), emitted=row["emitted"]))
            actual = dict(status="ok", after=_snapshot(m), trace=trace)
        except ModelError as error:
            fault = _fault(error)
            if not fault or _snapshot(m) != before or len(m.trace) != start:
                return hits, contexts, dict(case=case["id"], index=index, before=before,
                                            expected=expected, actual=dict(error=str(error), after=_snapshot(m)))
            actual = dict(status="error", fault=fault)
            if actual != expected:
                actual.update(error=str(error), after=_snapshot(m))
        if compact_sorted(actual) != compact_sorted(expected):
            return hits, contexts, dict(case=case["id"], index=index, before=before,
                                        command={k: v for k, v in step.items() if k != "expected"},
                                        expected=expected, actual=actual)
    return hits, contexts, None


def compact_sorted(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), allow_nan=False)


class SourceIndex:
    """Resolve all uses of a shared node. IDs belong to one ordered model revision."""
    def __init__(self, model, origins=None):
        self.revision = digest(model)
        self.graph = compile_graph(model)
        self.origins = deepcopy(origins or {})
        self.rules = model["transitions"]
        self.invariants = model["invariants"]
        self.requirements = model["requirements"]
        if origins is not None:
            if set(origins) != {r["id"] for r in self.rules}:
                raise ValueError("Source map rule set differs")
            for rule in self.rules:
                entry = origins[rule["id"]]
                if (entry.get("revision") != self.revision
                        or len(entry["actions"]) != len(rule["actions"])
                        or entry["requirements"] != {k: self.requirements[k] for k in rule["requirements"]}):
                    raise ValueError("Stale source map")

    def find(self, *, node=None, requirement=None, rule=None):
        if node is not None and (type(node) is not int or not 0 <= node < len(self.graph.nodes)):
            raise ValueError("Unknown DAG node")
        matches = set()
        if node is not None:
            # Children precede parents. One pass finds all ancestors, including shared uses.
            for i, item in enumerate(self.graph.nodes):
                if i == node or any(child in matches for child in item.children):
                    matches.add(i)
        results = []
        for root in self.graph.roots:
            path = root.path
            if node is not None and root.node not in matches:
                continue
            is_rule = path[0] == "transitions"
            row = (self.rules if is_rule else self.invariants)[path[1]]
            if rule is not None and (not is_rule or row["id"] != rule):
                continue
            if requirement is not None and requirement not in row["requirements"]:
                continue
            entry = self.origins.get(row["id"]) if is_rule else None
            site = None
            if entry:
                site = entry["actions"][path[3]] if path[2] == "actions" else entry["rule"]
            results.append(dict(path=list(path), root=root.node, id=row["id"], site=site,
                                requirements={k: self.requirements[k] for k in row["requirements"]}))
        return deepcopy(results)

    def explain(self, original, edited, key):
        """Attach baseline locations only. Inserted actions have no original source line."""
        rid = original["id"]
        uses = self.find(rule=rid)
        if key == "guard":
            changes = [dict(role="guard", uses=[u for u in uses if u["path"][2] == "guard"])]
        else:
            before, after = original["actions"], edited["actions"]
            changes = []
            for i in range(max(len(before), len(after))):
                if i < min(len(before), len(after)) and compact(before[i]) == compact(after[i]):
                    continue
                site = None
                if rid in self.origins and i < len(before):
                    site = self.origins[rid]["actions"][i]
                changes.append(dict(role="action", index=i, site=site,
                                    uses=[u for u in uses if u["path"][2:4] == ["actions", i]]))
        return deepcopy(dict(revision=self.revision, rule=rid, changes=changes,
                             requirements={k: self.requirements[k] for k in original["requirements"]}))


class Session:
    """Index successful traces in memory. No certificate or untrusted cache is reused."""
    def __init__(self, model, cases, *, origins=None):
        self._model = deepcopy(validate(model))
        if self._model["ir_version"] not in ("0.6", "0.7"):
            raise ValueError("Expected ordered IR 0.6 or 0.7")
        self._sources = SourceIndex(self._model, origins) if origins is not None else None
        self._cases, self._index = {}, {}
        for case in cases:
            name = case["id"]
            if name in self._cases:
                raise ValueError("Duplicate case ID")
            self._cases[name] = deepcopy(case)
            hits, contexts, failure = _check_case(self._model, case)
            if failure:
                raise ValueError(failure)
            self._index[name] = (hits, contexts)

    def snapshot(self):
        return deepcopy(self._model)

    def transition(self, rid):
        return deepcopy(next(r for r in self._model["transitions"] if r["id"] == rid))

    def query(self, *, variable=None, requirement=None, node=None):
        uses = None
        if node is not None or self._sources is not None:
            if self._sources is None:
                self._sources = SourceIndex(self._model)
            uses = self._sources.find(node=node, requirement=requirement)
            matched = {(u["path"][0], u["id"]) for u in uses}
        rules = {}
        for r in self._model["transitions"]:
            if node is not None and ("transitions", r["id"]) not in matched:
                continue
            d = dependencies(r)
            if variable is not None and variable not in d["reads"] + d["writes"]:
                continue
            if requirement is not None and requirement not in d["requirements"]:
                continue
            rules[r["id"]] = dict(d, event=r["event"], source=r["from"], target=r["to"],
                                  cases=[n for n, (hits, _) in self._index.items() if r["id"] in hits])
        inv = [i["id"] for i in self._model["invariants"]
               if (variable is None or variable in reads(i["assert"]))
               and (requirement is None or requirement in i["requirements"])
               and (node is None or ("invariants", i["id"]) in matched)]
        result = dict(revision=digest(self._model), rules=rules, invariants=inv,
                      requirements=self._model["requirements"])
        if uses is not None:
            result["uses"] = [u for u in uses if u["id"] in (rules if u["path"][0] == "transitions" else inv)]
        return deepcopy(result)

    def _plan(self, patch):
        if set(patch) != {"revision", "transition", "operation", "value"}:
            raise ValueError("Malformed patch")
        if patch["revision"] != digest(self._model):
            raise ValueError("Stale model revision")
        rid, op = patch["transition"], patch["operation"]
        key = {"replace_guard": "guard", "replace_actions": "actions"}.get(op)
        if not key:
            raise ValueError("Unknown patch operation")
        candidate = self.snapshot()
        row = next((r for r in candidate["transitions"] if r["id"] == rid), None)
        if row is None:
            raise ValueError("Unknown transition")
        previous = dependencies(row)
        row[key] = deepcopy(patch["value"])
        validate(candidate)
        current = dependencies(row)
        context = (row["from"], row["event"])
        changed = set(previous["writes"] + current["writes"])
        report = dict(transition=rid, old_revision=patch["revision"], revision=digest(candidate),
                      affected_invariants=[i["id"] for i in candidate["invariants"]
                                           if reads(i["assert"]) & changed],
                      proof_status="requires_fresh_verification", checked=[], reused=[])
        reasons = {}
        for name, (hits, contexts) in self._index.items():
            # Changing a guard can enable a previously unselected sibling.
            # Failed batches discard partial traces, so their dependencies are unknown.
            failed = any(s["expected"]["status"] == "error" for s in self._cases[name]["steps"])
            relevant = context in contexts if key == "guard" else rid in hits
            if relevant:
                reasons[name] = "guard_context" if key == "guard" else "executed"
            elif failed:
                reasons[name] = "rollback"
            else:
                report["reused"].append(name)
        return candidate, row, key, report, reasons

    def impact(self, patch):
        """Validate and explain the replay plan without running or committing the edit."""
        _, _, _, report, reasons = self._plan(patch)
        covered = any(reason != "rollback" for reason in reasons.values())
        return dict(report, status="preview", planned=reasons, covered=covered)

    def edit(self, patch, *, lean_out=None):
        candidate, row, key, report, reasons = self._plan(patch)
        updated = {}
        for name in reasons:
            report["checked"].append(name)
            new_hits, new_contexts, failure = _check_case(candidate, self._cases[name])
            if failure:
                if self._sources is not None:
                    failure["baseline"] = self._sources.explain(self.transition(row["id"]), row, key)
                return dict(report, status="rejected", counterexample=deepcopy(failure))
            updated[name] = (new_hits, new_contexts)
        if not any(reason != "rollback" for reason in reasons.values()):
            return dict(report, status="uncovered")
        if lean_out is not None:
            from .lean_timed07 import verify
            checked = verify(candidate, [self._cases[n] for n in updated], lean_out)
            report["proof_status"] = "affected_finite_examples_checked"
            report["kernel_checked"] = list(checked["axioms"])
        if report["revision"] != report["old_revision"]:
            self._sources = None
        self._model = candidate
        self._index.update(updated)
        return dict(report, status="replay_passed")


def _difference(want, got, path=()):
    """Prefer the first divergent transition to the resulting final snapshot."""
    if type(want) is type(got):
        if isinstance(want, dict):
            order = ("status", "fault", "trace", "rule", "event", "at_ms", "emitted", "after")
            keys = want.keys() | got.keys()
            for k in [k for k in order if k in keys] + sorted(keys.difference(order)):
                if k not in want or k not in got:
                    return path + (k,), k in want, k in got, "present"
                diff = _difference(want[k], got[k], path + (k,))
                if diff:
                    return diff
            return None
        if isinstance(want, list):
            for i, (a, b) in enumerate(zip(want, got)):
                diff = _difference(a, b, path + (i,))
                if diff:
                    return diff
            if len(want) == len(got):
                return None
            return path, len(want), len(got), "length"
        if want == got:
            return None

    def small(value):
        if isinstance(value, (dict, list)):
            return dict(type=type(value).__name__, length=len(value))
        return value[:96] + "…" if isinstance(value, str) and len(value) > 96 else value

    return path, small(want), small(got), "value"


def brief(report):
    """Compact display only. Verification always compares complete observations."""
    failure = report.get("counterexample")
    if not failure:
        return report
    got = failure["actual"]
    path, want, actual, mode = _difference(failure["expected"], got)
    if got.get("status") == "error":
        hint = {"conflict": "Check overlapping guards in this state and event.",
                "uncovered": "Check the guard and source state.",
                "invariant": "Check writes against the transition invariants.",
                "badDelay": "Check that the timer delay is positive."}.get(
                    got.get("fault"), "Inspect the failed command and its pre-state.")
    elif "emitted" in path:
        hint = "Check the emitted field and the order of local captures."
    elif "timers" in path or "at_ms" in path:
        hint = "Check timer deadlines, cancellation and firing order."
    elif "rule" in path or path == ("trace",):
        hint = "Check guard selection and event order."
    else:
        hint = "Check ordered assignments to the differing field."
    result = dict(status=report["status"], transition=report["transition"],
                  case=failure["case"], step=failure["index"], path=list(path),
                  comparison=mode, expected=want, actual=actual, hint=hint)
    if got.get("status") == "error":
        result["fault"] = got.get("fault", "unknown")
    if "baseline" in failure:
        base = failure["baseline"]
        result["requirements"] = list(base["requirements"])
        sites = []
        for change in base["changes"]:
            site = change.get("site") or next((u["site"] for u in change["uses"] if u["site"]), None)
            if site and site not in sites:
                sites.append(site)
        result["sites"] = sites[:3]
        result["additional_sites"] = max(0, len(sites) - 3)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--cases", type=Path)
    parser.add_argument("--variable")
    parser.add_argument("--origins", type=Path)
    parser.add_argument("--node", type=int)
    parser.add_argument("--requirement")
    parser.add_argument("--patch", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--lean-out", type=Path)
    parser.add_argument("--impact", action="store_true", help="Preview affected cases only")
    parser.add_argument("--brief", action="store_true", help="Show the first replay difference")
    options = parser.parse_args()
    if (options.impact or options.brief) and not options.patch:
        parser.error("--impact and --brief require --patch")
    if options.impact and (options.output or options.lean_out):
        parser.error("--impact cannot write a model or run Lean")
    session = Session(load(options.model), json.loads(options.cases.read_text()) if options.cases else [],
                      origins=json.loads(options.origins.read_text()) if options.origins else None)
    if options.patch:
        patch = json.loads(options.patch.read_text())
        if options.impact:
            print(json.dumps(session.impact(patch), indent=2))
            return 0
        result = session.edit(patch, lean_out=options.lean_out)
        if result["status"] == "replay_passed" and options.output:
            data = compact(encode(session.snapshot()))
            with options.output.open("x") as stream:
                stream.write(data + "\n")
        print(json.dumps(brief(result) if options.brief else result, indent=2))
        return int(result["status"] != "replay_passed")
    print(json.dumps(session.query(variable=options.variable, requirement=options.requirement, node=options.node), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
