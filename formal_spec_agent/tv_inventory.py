"""Independent Translation-Validation coverage inventory & reporting (`fsa-tv-report-v1`).

Enumerates modules, states, variables, events, timers, messages, rules,
`*_cert` call sites directly from delivered `.c` files (separate from
`manifest.json`), and actual system callers in `<system_prefix>.c`.
Denominators are always computed strictly from frozen IR inputs — never from
passing tasks — and empty/unverified tasks never report `pass`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

from .tv_c_frontend import _scan_raw_cert_calls


SCHEMA = 'fsa-tv-report-v1'
STATUS_BUCKETS = (
    'lean_proved',
    'external_tool_proved',
    'bounded',
    'contract_dependent',
    'unsupported',
    'failed',
    'not_run',
)


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _scan_system_callers(sys_c: Path, prefix: str) -> list[dict[str, Any]]:
    if not sys_c.is_file():
        return []
    pat = re.compile(rf'\b({re.escape(prefix)}_(?:init|step_ws|tick_one_ws|next_due_ms|check_invariants|step|tick))\s*\(')
    callers: list[dict[str, Any]] = []
    for lineno, line in enumerate(sys_c.read_text(encoding='utf-8').splitlines(), start=1):
        for m in pat.finditer(line):
            callers.append({'line': lineno, 'callee': m.group(1)})
    return callers


def build_inventory(
    recipe_path: Path,
    gen_dir: Path,
    *,
    existing_tv_results: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    recipe_p = Path(recipe_path).resolve()
    gen_p = Path(gen_dir).resolve()
    recipe = json.loads(recipe_p.read_text(encoding='utf-8'))
    manifest_path = gen_p / 'manifest.json'
    manifest = json.loads(manifest_path.read_text(encoding='utf-8')) if manifest_path.is_file() else {}
    sys_prefix = recipe.get('system_prefix') or manifest.get('system_prefix') or 'system'
    sys_c = gen_p / f'{sys_prefix}.c'
    prev = existing_tv_results or {}

    raw_mods = recipe.get('modules', {})
    if not isinstance(raw_mods, dict) or not raw_mods:
        raise ValueError(f'Empty or invalid modules in recipe: {recipe_p}')

    modules_out: dict[str, Any] = {}
    bucket_counts = {b: 0 for b in STATUS_BUCKETS}
    total_rules = 0
    total_cert_calls_actual_c = 0
    total_cert_calls_manifest = 0

    for mod_id, mspec in raw_mods.items():
        model_path = (recipe_p.parent / mspec['model']).resolve()
        model = json.loads(model_path.read_text(encoding='utf-8'))
        pfx = mspec['prefix']
        c_path = gen_p / f'{pfx}.c'
        h_path = gen_p / f'{pfx}.h'
        m_meta = (manifest.get('modules') or {}).get(mod_id, {})

        n_states = len(model.get('states', []))
        n_vars = len(model.get('variables', {}))
        n_bvars = sum(1 for v in model.get('variables', {}).values() if v.get('type') == 'bytes')
        n_svars = n_vars - n_bvars
        n_events = len(model.get('events', {}))
        n_timers = len(model.get('timers', {}))
        n_msgs = len(model.get('messages', {}))
        n_rules = len(model.get('transitions', []))
        n_invs = len(model.get('invariants', []))

        cert_hits = _scan_raw_cert_calls(c_path) if c_path.is_file() else []
        manifest_elided = int(m_meta.get('proof_elided_ops', 0))
        sys_callers = _scan_system_callers(sys_c, pfx)

        total_rules += n_rules
        total_cert_calls_actual_c += len(cert_hits)
        total_cert_calls_manifest += manifest_elided

        tv_entry = prev.get(mod_id)
        if tv_entry is not None:
            status = tv_entry['status']
            if status not in STATUS_BUCKETS:
                raise ValueError(f'Invalid TV status bucket {status!r} for {mod_id}')
        else:
            status = 'not_run'
        bucket_counts[status] += 1

        subset_hint = 'scalar_efsm' if (n_bvars == 0 and n_timers == 0 and n_msgs == 0) else 'extended_efsm'
        modules_out[mod_id] = {
            'prefix': pfx,
            'ir_version': model.get('ir_version'),
            'semantics': model.get('semantics'),
            'model': str(mspec['model']),
            'model_sha256': _sha256_file(model_path),
            'c_file': f'{pfx}.c',
            'c_sha256': _sha256_file(c_path) if c_path.is_file() else None,
            'h_file': f'{pfx}.h',
            'h_sha256': _sha256_file(h_path) if h_path.is_file() else None,
            'subset': subset_hint,
            'counts': {
                'states': n_states,
                'scalar_vars': n_svars,
                'byte_vars': n_bvars,
                'events': n_events,
                'timers': n_timers,
                'messages': n_msgs,
                'rules': n_rules,
                'invariants': n_invs,
            },
            'cert_calls_actual_c': len(cert_hits),
            'cert_calls_manifest': manifest_elided,
            'cert_call_lines': [h['line'] for h in cert_hits],
            'system_callers': sys_callers,
            'status': status,
            'tv_details': tv_entry,
        }

    overall_status = 'unverified'
    if bucket_counts['failed'] > 0:
        overall_status = 'failed'
    elif bucket_counts['lean_proved'] == len(modules_out):
        overall_status = 'lean_proved'
    elif bucket_counts['lean_proved'] > 0:
        overall_status = 'partial'

    return {
        'schema': SCHEMA,
        'status': overall_status,
        'recipe': str(recipe_p.name),
        'recipe_sha256': _sha256_file(recipe_p),
        'system_c_sha256': _sha256_file(sys_c) if sys_c.is_file() else None,
        'fast_dispatch': bool(manifest.get('fast_dispatch', False)),
        'denominator_modules': len(modules_out),
        'denominator_rules': total_rules,
        'cert_calls_actual_c_total': total_cert_calls_actual_c,
        'cert_calls_manifest_total': total_cert_calls_manifest,
        'bucket_counts': bucket_counts,
        'modules': modules_out,
    }


def render_summary_md(report: dict[str, Any]) -> str:
    lines = [
        '# Translation Validation Coverage Inventory',
        '',
        f"- Overall status: `{report['status']}`",
        f"- Modules (frozen IR denominator): **{report['denominator_modules']}** ({report['denominator_rules']} rules)",
        f"- `fsa_rt_*_cert` call sites: **{report['cert_calls_actual_c_total']}** actual in `.c` vs **{report['cert_calls_manifest_total']}** recorded in `manifest.json`",
        f"- Buckets: `{json.dumps(report['bucket_counts'])}`",
        '',
        '| Module | Prefix | Subset | States | Vars (S/B) | Timers | Rules | `*_cert` (C/M) | Status |',
        '|---|---|---|---:|---:|---:|---:|---:|---|',
    ]
    for mod_id, m in report['modules'].items():
        c = m['counts']
        lines.append(
            f"| `{mod_id}` | `{m['prefix']}` | `{m['subset']}` | {c['states']} | "
            f"{c['scalar_vars']}/{c['byte_vars']} | {c['timers']} | {c['rules']} | "
            f"{m['cert_calls_actual_c']}/{m['cert_calls_manifest']} | `{m['status']}` |"
        )
    return '\n'.join(lines) + '\n'


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('recipe', type=Path)
    parser.add_argument('--gen-dir', type=Path, required=True)
    parser.add_argument('--results', type=Path, default=None, help='Optional JSON map of module -> verified TV result.')
    parser.add_argument('--out', type=Path, default=None)
    parser.add_argument('--summary-md', type=Path, default=None)
    args = parser.parse_args(argv)
    try:
        prev = json.loads(args.results.read_text(encoding='utf-8')) if args.results else None
        report = build_inventory(args.recipe, args.gen_dir, existing_tv_results=prev)
        text = json.dumps(report, indent=2) + '\n'
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(text, encoding='utf-8')
        else:
            sys.stdout.write(text)
        if args.summary_md is not None:
            args.summary_md.parent.mkdir(parents=True, exist_ok=True)
            args.summary_md.write_text(render_summary_md(report), encoding='utf-8')
        return 0
    except (ValueError, OSError, KeyError, json.JSONDecodeError) as exc:
        print(json.dumps({'schema': SCHEMA, 'status': 'rejected', 'reason': str(exc)}), file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
