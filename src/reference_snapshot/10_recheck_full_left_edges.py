#!/usr/bin/env python3
"""Recheck full region-(b) left edges and regions (b),(c) for the seven cases.

Uses saved case parameters and preserves the expensive region-(a) reports.
Run with the same Python environment as the Arb certifiers. No GP run is needed.
"""
from pathlib import Path
import argparse
import json
import os
import shutil
import subprocess
import sys
from datetime import datetime

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'output'
CASES = [-3, -4, 5, -7, -8, 8, -22440]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--d', type=int, nargs='+', default=CASES)
    parser.add_argument('--recheck-boundary', action='store_true',
                        help='also re-evaluate every region-(a) boundary value on the retained GP mesh')
    args = parser.parse_args()
    run = OUT / 'full_left_recheck' / datetime.now().strftime('%Y%m%d_%H%M%S')
    run.mkdir(parents=True)
    results = []
    for d in args.d:
        tag = f'm{abs(d)}_d{d}'
        cert_dir = OUT / f'arb_certification_{tag}'
        original = json.loads((cert_dir / f'certificate_{tag}.json').read_text())
        bc_file = cert_dir / f'regions_bc_certificate_{tag}.json'
        config_path = OUT / 'candidate_runs' / f'candidate_{tag}.json'
        if config_path.exists():
            config = json.loads(config_path.read_text())
        else:
            saved = ROOT / 'revision_geometry_20261006' / 'before' / f'arb_certification_{tag}' / f'regions_bc_certificate_{tag}.json'
            prior = json.loads(saved.read_text())
            config = {'m': str(abs(d)), 'd': str(d), 'M1': str(prior['region_c']['M1'])}
        for key in ('X', 't0', 'y0'):
            config[key] = original[key]
        snapshot = run / f'candidate_{tag}.json'
        snapshot.write_text(json.dumps(config, indent=2) + '\n')
        backup = run / f'before_{tag}'
        backup.mkdir()
        for path in cert_dir.glob('*.json'):
            shutil.copy2(path, backup / path.name)
        env = os.environ.copy()
        env['POLYMATH_CONFIG'] = str(snapshot)
        env.pop('POLYMATH_M_OVERRIDE', None)
        result = {'m': abs(d), 'd': d, 'config': str(snapshot)}
        steps = []
        if args.recheck_boundary:
            steps.append(('04_certify_region_a.py', ['--boundary-only']))
        steps += [('04_certify_region_a.py', ['--full-left-only']),
                  ('05_certify_regions_bc.py', [])]
        for stage, (script, options) in enumerate(steps):
            log = run / f'{tag}_{stage}_{script[:-3]}.log'
            print(f'{tag}: {script} {" ".join(options)}', flush=True)
            with log.open('w') as stream:
                proc = subprocess.run([sys.executable, '-u', str(ROOT / script), *options],
                                      env=env, stdout=stream, stderr=subprocess.STDOUT)
            if proc.returncode:
                result.update(status='failed', stage=script, log=str(log))
                print(log.read_text()[-3000:], flush=True)
                break
        else:
            bc = json.loads(bc_file.read_text())
            edge = json.loads((cert_dir / f'left_edge_full_{tag}.json').read_text())
            result.update(status=bc['status'], left_edge=edge['left_edge'],
                          region_b=bc['region_b'], region_c=bc['region_c'])
            print(f"{tag}: passed; left clearance = {bc['region_b']['left_edge_clearance_lower']}", flush=True)
        results.append(result)
        (run / 'summary.json').write_text(json.dumps(results, indent=2) + '\n')
    print('Summary:', run / 'summary.json')
    if any(r['status'] != 'passed' for r in results):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
