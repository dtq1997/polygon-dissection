"""[Codex] Reproduce the local checks. Does not load or install dependencies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def integrity():
    seen=set()
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        expected, name = line.split('  ', 1)
        if name in seen:
            raise SystemExit(f'duplicate manifest entry: {name}')
        seen.add(name)
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest() != expected:
            raise SystemExit(f'checksum mismatch: {name}')
    required={'../uniform-gcd-short.md','README.md','check.py','requirements.txt','lean-toolchain'}
    required.update('lean/'+name+'.lean' for name in ('C3Prefix', 'C2Actual', 'C2ForkChoice', 'C2Column', 'C2FiniteColumn', 'C2Restricted', 'C2OneField', 'C2Slope', 'SharedImports', 'PhysicalImports'))
    required.update('checks/'+name+'.py' for name in ('angle_box','stairs_box','c3_margins','coordinates','c3_identities','c2_checks'))
    if seen != required:
        raise SystemExit(f'wrong manifest entries: {seen ^ required}')
    print('SHA-256 checked', flush=True)


def lean(compiler):
    version = subprocess.check_output([compiler, '--version'], text=True)
    print(version.strip(), flush=True)
    if not re.search(r'version 4\.37\.1\b', version):
        raise SystemExit('Lean 4.37.1 is required for this reproduction')
    with TemporaryDirectory(dir=ROOT) as work:
        env = dict(os.environ, LEAN_PATH=work)
        for name in ('C3Prefix', 'C2Actual', 'C2ForkChoice', 'C2Column', 'C2FiniteColumn', 'C2Restricted', 'C2OneField', 'C2Slope', 'SharedImports', 'PhysicalImports'):
            src = ROOT/'lean'/(name+'.lean')
            body = src.read_text()
            if re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx)\b', body):
                raise SystemExit(f'unsupported proof in {name}')
            result = subprocess.run(
                [compiler, '-j1', '-o', str(Path(work)/(name+'.olean')), src.name],
                cwd=src.parent, env=env, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT)
            print(result.stdout, end='')
            result.check_returncode()
            reports = re.findall(r"^'[^']+' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                                 result.stdout, re.M)
            if not reports or len(reports) != body.count('#print axioms'):
                raise SystemExit(f'incomplete axiom report for {name}')
            for row in reports:
                if row and set(row.split(', ')) - ALLOWED:
                    raise SystemExit(f'unexpected axioms: {row}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('part', nargs='?', choices=('geometry','algebra','lean','all'), default='all')
    parser.add_argument('--compiler', default='lean', help='path to a Lean 4.37.1 executable')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    integrity()
    print('Python', sys.version.split()[0], flush=True)
    groups = {'geometry': ('angle_box','stairs_box','c3_margins'),
              'algebra': ('c3_identities','coordinates','c2_checks')}
    for group, scripts in groups.items():
        if args.part in ('all',group):
            for script in scripts:
                subprocess.run([sys.executable, '-B', f'{script}.py'], cwd=ROOT/'checks', check=True)
    if args.part in ('lean','all'):
        lean(args.compiler)


if __name__ == '__main__':
    main()
