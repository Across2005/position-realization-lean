"""Self-contained build and axiom audit for PositionRealization + CountingAndCost.

Compiles the four vendored dependency modules from source (vendor/qn_lean), then
PositionRealization.lean and CountingAndCost.lean, and audits every public theorem
of the two main modules with `#print axioms`.

Requirements: Lean 4 v4.35.0-rc2 toolchain and a Mathlib build checkout at commit
3b2fec77445bc056c5a530b305e8b8bdeceb4d33.

Environment variables (optional):
  MATHLIB_PROJECT_DIR : directory of a Lean project with Mathlib `.lake` built
                        (defaults to the project root if it uses lake-manifest,
                        or auto-detects via `lake env printenv LEAN_PATH`).
  LAKE_BIN            : path to lake executable (defaults to PATH lookup).
"""

import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

DIR = Path(__file__).resolve().parent
VENDOR = DIR / 'vendor' / 'qn_lean'

VENDOR_MODULES = ['QnPeano', 'PhysicsAlgebra', 'SupplementaryMath', 'QuantumStructures']
MAIN_MODULES = [('PositionRealization', 'PositionRealization'),
                ('CountingAndCost', 'CountingCost')]

THEOREM_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_\'.!?]+)',
    re.M,
)


def strip_comments(text: str) -> str:
    out = []
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        if depth == 0 and text.startswith('--', i):
            j = text.find('\n', i)
            if j == -1:
                break
            out.append('\n')
            i = j + 1
        elif text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith('-/', i):
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return ''.join(out)


def find_lake() -> str:
    env_lake = os.environ.get('LAKE_BIN')
    if env_lake:
        return env_lake
    on_path = shutil.which('lake') or shutil.which('lake.exe')
    if on_path:
        return on_path
    fallback = Path(r'C:\Users\19207\.elan\bin\lake.exe')
    if fallback.exists():
        return str(fallback)
    raise RuntimeError('lake executable not found; set LAKE_BIN.')


def find_mathlib_project() -> Path:
    env_proj = os.environ.get('MATHLIB_PROJECT_DIR')
    if env_proj:
        return Path(env_proj)
    default_local = Path(r'E:\知识\高维算术工作台\lean\NaturalProof-Lean')
    if default_local.exists():
        return default_local
    return DIR


def main():
    t0 = time.time()
    lake = find_lake()
    proj = find_mathlib_project()
    lp = subprocess.run(
        [lake, 'env', 'printenv', 'LEAN_PATH'],
        cwd=str(proj), capture_output=True, text=True,
        encoding='utf-8', errors='replace', check=True,
    ).stdout.strip()

    env = os.environ.copy()
    env['LEAN_PATH'] = (
        str(DIR) + os.pathsep + str(VENDOR) + os.pathsep + lp
    )

    summary = {
        'environment': {
            'lean_toolchain': 'leanprover/lean4:v4.35.0-rc2',
            'mathlib_git_rev': '3b2fec77445bc056c5a530b305e8b8bdeceb4d33',
        },
        'vendor_compilation': [],
        'main_modules': [],
        'total_public_theorems': 0,
        'sorry_count': 0,
        'sorryAx': 0,
    }

    # 1. Compile vendor sources from source (proves self-containedness)
    for mod in VENDOR_MODULES:
        src = VENDOR / f'{mod}.lean'
        olean = VENDOR / f'{mod}.olean'
        r = subprocess.run(
            [lake, 'env', 'lean', f'--root={VENDOR}', '-o', str(olean), str(src)],
            cwd=str(proj), env=env, capture_output=True, text=True,
            encoding='utf-8', errors='replace',
        )
        out = (r.stdout or '') + (r.stderr or '')
        warns = out.count('warning:')
        summary['vendor_compilation'].append({
            'module': mod, 'exit_code': r.returncode, 'warnings': warns,
        })
        print(f'[vendor] {mod}: exit={r.returncode}, warnings={warns}')
        if r.returncode != 0 or warns != 0:
            (DIR / 'build_failure.log').write_text(out, encoding='utf-8')
            print(out)
            sys.exit(1)

    # 2. Compile main modules
    for mod, ns in MAIN_MODULES:
        src = DIR / f'{mod}.lean'
        olean = DIR / f'{mod}.olean'
        code = strip_comments(src.read_text(encoding='utf-8'))
        sorry_hits = re.findall(r'\b(sorry|admit)\b', code)
        names = THEOREM_RE.findall(code)
        r = subprocess.run(
            [lake, 'env', 'lean', f'--root={DIR}', '-o', str(olean), str(src)],
            cwd=str(proj), env=env, capture_output=True, text=True,
            encoding='utf-8', errors='replace',
        )
        out = (r.stdout or '') + (r.stderr or '')
        warns = out.count('warning:')
        summary['main_modules'].append({
            'module': mod, 'namespace': ns, 'exit_code': r.returncode,
            'warnings': warns, 'sorry_tokens': len(sorry_hits),
            'public_theorems': [f'{ns}.{n}' for n in names],
            'count': len(names),
        })
        summary['total_public_theorems'] += len(names)
        summary['sorry_count'] += len(sorry_hits)
        print(f'{mod}: exit={r.returncode}, warnings={warns}, public_thms={len(names)}, sorry={len(sorry_hits)}')
        if r.returncode != 0 or warns != 0 or sorry_hits:
            (DIR / 'build_failure.log').write_text(out, encoding='utf-8')
            print(out)
            (DIR / 'verification_report.json').write_text(
                json.dumps(summary, ensure_ascii=False, indent=2), encoding='utf-8')
            sys.exit(1)

    # 3. Axiom audit of all public theorems of main modules
    ax_lines = [f'import {mod}' for mod, _ in MAIN_MODULES] + ['']
    for entry in summary['main_modules']:
        for fullname in entry['public_theorems']:
            ax_lines.append(f'#print axioms {fullname}')
    ax_path = DIR / 'AxiomCheck.lean'
    ax_path.write_text('\n'.join(ax_lines) + '\n', encoding='utf-8')
    ra = subprocess.run(
        [lake, 'env', 'lean', f'--root={DIR}', str(ax_path)],
        cwd=str(proj), env=env, capture_output=True, text=True,
        encoding='utf-8', errors='replace',
    )
    ax_out = (ra.stdout or '') + (ra.stderr or '')
    (DIR / 'axiom_audit.log').write_text(ax_out, encoding='utf-8')

    axiom_lists = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', ax_out)
    none_count = len(re.findall(r'does not depend on any axioms', ax_out))
    all_axioms = set()
    for lst in axiom_lists:
        all_axioms.update(a.strip() for a in lst.split(',') if a.strip())

    summary['axiom_audit_exit_code'] = ra.returncode
    summary['axiom_results_parsed'] = len(axiom_lists) + none_count
    summary['axioms_observed'] = sorted(all_axioms)
    summary['sorryAx'] = 1 if 'sorryAx' in ax_out else 0
    summary['elapsed_seconds'] = round(time.time() - t0, 2)
    summary['ok'] = (
        ra.returncode == 0
        and summary['axiom_results_parsed'] == summary['total_public_theorems']
        and summary['sorryAx'] == 0
        and summary['sorry_count'] == 0
        and all_axioms.issubset({'propext', 'Classical.choice', 'Quot.sound'})
    )
    (DIR / 'verification_report.json').write_text(
        json.dumps(summary, ensure_ascii=False, indent=2), encoding='utf-8')
    print(json.dumps({k: summary[k] for k in [
        'total_public_theorems', 'sorry_count', 'axioms_observed',
        'axiom_results_parsed', 'sorryAx', 'ok', 'elapsed_seconds'
    ]}, ensure_ascii=False, indent=2))
    if not summary['ok']:
        sys.exit(2)


if __name__ == '__main__':
    main()
