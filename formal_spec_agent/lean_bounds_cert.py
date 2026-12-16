"""Extract and verify hash-pinned Lean 4 range & byte-length certificates (`fsa-lean-bounds-cert-v1`)."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

from protocol_lab.ir import load

from .codegen_lib import _OVF_FREE_LIM, _expr_int_bounds, _expr_refs_var
from .nfr_spec import extract_model_bounds

SCHEMA = 'fsa-lean-bounds-cert-v1'


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _expr_in_range(expr: Any, safe_bounds: dict[str, tuple[int, int]], lo: int, hi: int) -> bool:
    """Return True if `expr` is conservatively bounded inside `[lo, hi]` under `safe_bounds`."""
    b = _expr_int_bounds(expr, safe_bounds)
    return b is not None and b[0] >= lo and b[1] <= hi


def _is_elision_safe(model: dict, vname: str, lo: int | None, hi: int | None) -> bool:
    """Ensure `vname` cannot be mid-transition assigned an unbounded value before a subsequent read.

    Step invariants only hold at committed rule boundaries. If a rule writes `vname` at
    action `i` and reads `vname` at action `j > i` (or in `target_cases`), any intermediate
    value must remain safely inside `[-_OVF_FREE_LIM, _OVF_FREE_LIM]` (conservatively `[lo, hi]`).
    """
    if lo is None or hi is None:
        return False
    if lo < -_OVF_FREE_LIM or hi > _OVF_FREE_LIM or lo > hi:
        return False

    for rule in model.get('transitions', []):
        acts = rule.get('actions', [])
        dirty = False
        for act in acts:
            k, p = next(iter(act.items()))
            if k == 'set':
                if dirty and _expr_refs_var(p['value'], vname):
                    return False
                if p['var'] == vname:
                    # Wait: only mark dirty if overwritten with an expression not guaranteed in [lo, hi]
                    safe_scope = {} if dirty else {vname: (lo, hi)}
                    dirty = not _expr_in_range(p['value'], safe_scope, lo, hi)
                continue
            if dirty:
                if k in ('emit', 'emit_if'):
                    if k == 'emit_if' and _expr_refs_var(p['when'], vname):
                        return False
                    if any(_expr_refs_var(fv, vname) for fv in p.get('fields', {}).values()):
                        return False
                if k in ('arm', 'arm_if'):
                    if k == 'arm_if' and _expr_refs_var(p['when'], vname):
                        return False
                    if _expr_refs_var(p['delay_ms'], vname):
                        return False
                if k == 'cancel_if' and _expr_refs_var(p['when'], vname):
                    return False
        if dirty:
            for tc in rule.get('target_cases', []):
                if _expr_refs_var(tc['when'], vname):
                    return False
    return True


def _verify_formal_manifest(
    mod_id: str,
    model_path: Path,
    recipe_dir: Path,
    formal_map: dict[str, dict],
    repo_root: Path,
) -> str | None:
    if not formal_map:
        return None
    fentry = formal_map.get(mod_id)
    if fentry is None:
        raise ValueError(f'Module {mod_id!r} missing from formal framework manifest')
    fmodel = (repo_root / fentry['model']).resolve()
    if fmodel != model_path.resolve():
        raise ValueError(f'Model path mismatch for {mod_id}: {fmodel} != {model_path}')
    man_path = (repo_root / fentry['manifest']).resolve()
    man_sha = _sha256(man_path)
    if man_sha != fentry['proof_manifest_sha256']:
        raise ValueError(f'Formal proof manifest SHA-256 mismatch for {mod_id}')
    man = json.loads(man_path.read_text(encoding='utf-8'))
    pinned_model_hashes = man.get('model', {})
    expected_m_sha = pinned_model_hashes.get(model_path.name)
    actual_m_sha = _sha256(model_path)
    if expected_m_sha != actual_m_sha:
        raise ValueError(
            f'Model {model_path.name} hash {actual_m_sha} differs from Lean manifest {expected_m_sha}'
        )
    return man_sha


def build_bounds_cert(recipe_path: Path, formal_framework_json: Path | None = None) -> dict:
    """Extract a hash-pinned `fsa-lean-bounds-cert-v1` certificate from verified models."""
    recipe_path = Path(recipe_path).resolve()
    recipe_dir = recipe_path.parent
    recipe = json.loads(recipe_path.read_text(encoding='utf-8'))

    formal_map: dict[str, dict] = {}
    fw_commit = None
    repo_root = recipe_dir.parent
    if formal_framework_json is not None:
        formal_path = Path(formal_framework_json).resolve()
        fw = json.loads(formal_path.read_text(encoding='utf-8'))
        fw_commit = fw.get('commit')
        # Locate repo root above `formal/stack/framework.json`
        for anc in formal_path.parents:
            if (anc / 'model').is_dir():
                repo_root = anc
                break
        for ent in fw.get('modules', []):
            formal_map[ent['id']] = ent

    mod_certs = {}
    for mid, cfg in recipe['modules'].items():
        mpath = (recipe_dir / cfg['model']).resolve()
        model = load(mpath)
        formal_id = Path(cfg['model']).with_suffix('').as_posix()
        proof_man_sha = _verify_formal_manifest(
            formal_id, mpath, recipe_dir, formal_map, repo_root
        )
        bounds = extract_model_bounds(model)

        int_cert = {}
        for vname, b in sorted(bounds['int_bounds'].items()):
            lo, hi = b['lo'], b['hi']
            safe = _is_elision_safe(model, vname, lo, hi)
            int_cert[vname] = {
                'lo': lo,
                'hi': hi,
                'elision_safe': safe,
                'invariants': b['invariants'],
            }

        mod_certs[mid] = {
            'model': cfg['model'],
            'model_sha256': _sha256(mpath),
            'proof_manifest_sha256': proof_man_sha,
            'int_bounds': int_cert,
            'byte_len_bounds': bounds['byte_len_bounds'],
        }

    return {
        'schema': SCHEMA,
        'recipe': recipe_path.name,
        'recipe_sha256': _sha256(recipe_path),
        'formal_framework_commit': fw_commit,
        'modules': mod_certs,
    }


def verify_bounds_cert(
    cert: dict, recipe_path: Path, formal_framework_json: Path | None = None
) -> dict:
    """Verify that `cert` matches `recipe_path` and (if given) Lean proof manifests."""
    if not isinstance(cert, dict) or cert.get('schema') != SCHEMA:
        raise ValueError(f'Expected bounds certificate schema {SCHEMA!r}')
    fresh = build_bounds_cert(recipe_path, formal_framework_json=formal_framework_json)
    if cert.get('recipe_sha256') != fresh['recipe_sha256']:
        raise ValueError('Bounds certificate recipe_sha256 mismatch — regenerate certificate')
    if cert.get('modules') != fresh['modules']:
        raise ValueError('Bounds certificate modules mismatch — regenerate certificate')
    return cert


def cert_var_bounds_for_module(cert: dict, mod_id: str) -> tuple[dict[str, tuple[int, int]], dict[str, list[str]]]:
    """Return `(var_bounds, var_invariants)` of elision-safe integer variables for `mod_id`."""
    mcert = (cert.get('modules') or {}).get(mod_id, {})
    vbounds: dict[str, tuple[int, int]] = {}
    vinvs: dict[str, list[str]] = {}
    for vname, b in mcert.get('int_bounds', {}).items():
        if b.get('elision_safe') and b.get('lo') is not None and b.get('hi') is not None:
            vbounds[vname] = (int(b['lo']), int(b['hi']))
            vinvs[vname] = list(b.get('invariants', []))
    return vbounds, vinvs


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('recipe', type=Path)
    parser.add_argument('--formal-framework', type=Path, default=None)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args(argv)
    try:
        if args.verify:
            cert = json.loads(args.out.read_text(encoding='utf-8'))
            verify_bounds_cert(cert, args.recipe, formal_framework_json=args.formal_framework)
            print(json.dumps({'schema': SCHEMA, 'status': 'pass', 'mode': 'verify', 'modules': len(cert['modules'])}))
            return 0
        cert = build_bounds_cert(args.recipe, formal_framework_json=args.formal_framework)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(cert, indent=2) + '\n', encoding='utf-8')
        total_safe = sum(
            1
            for mc in cert['modules'].values()
            for vb in mc['int_bounds'].values()
            if vb['elision_safe']
        )
        print(json.dumps({'schema': SCHEMA, 'status': 'pass', 'modules': len(cert['modules']), 'elision_safe_vars': total_safe}))
        return 0
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        print(json.dumps({'status': 'rejected', 'reason': str(exc)}), file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
