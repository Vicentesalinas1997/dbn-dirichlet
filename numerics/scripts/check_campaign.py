#!/usr/bin/env python3
"""Check the selected new-mesh campaign from saved records; no new evaluations."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

from check_experiment import check_run
from reproduction_support import require, sha256

ROOT = Path(__file__).resolve().parents[1]


def check_campaign(runs, *, min_m=3, max_m=400):
    parameters = json.loads((ROOT/'inputs/paper_parameters.json').read_text())['cases']
    index = json.loads((ROOT/'results/new_mesh_m400_index.json').read_text())['cases']
    selected = {key: cfg for key, cfg in parameters.items() if min_m <= int(cfg['m']) <= max_m}
    require(bool(selected), 'No retained cases in this conductor range.')
    require(parameters.keys() == index.keys(), 'The result index and parameter list differ.')
    require(len(parameters) == 259, 'Expected 259 selected parameter groups.')
    require(sum(key.startswith('D1_') for key in parameters) == 242, 'Expected 242 D=1 groups.')
    require(sum(key.startswith('D34_') for key in parameters) == 17, 'Expected 17 D=3/4 variants.')
    results = []
    for key, config in selected.items():
        run = runs/key
        require(json.loads((run/'input_parameters.json').read_text()) == config,
                'Exact input mismatch: '+key)
        report = check_run(run)
        cap = '3/4' if key.startswith('D34_') else '1'
        require(cap in report['caps'], 'Required cap absent: '+key)
        bound = Fraction(config['t0']) + Fraction(config['y0'])**2/2
        require(Fraction(report['lambda_pair']) == bound, 'Bound mismatch: '+key)
        # A regenerated campaign may use different valid meshes and hashes.
        results.append(dict(case_id=key, **report))
        print('PASS', key, 'lambda='+str(bound), flush=True)
    return dict(status='passed', check_kind='saved_record_validation',
                recomputed_intervals=False, checked_groups=len(results),
                parameters_sha256=sha256(ROOT/'inputs/paper_parameters.json'), cases=results)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--runs', type=Path, default=ROOT/'runs/new_mesh_m400')
    p.add_argument('--min-m', type=int, default=3)
    p.add_argument('--max-m', type=int, default=400)
    p.add_argument('--output', type=Path, help='Optional NEW report file')
    a = p.parse_args()
    if a.output:
        require(not a.output.exists(), 'Choose a new output file.')
    report = check_campaign(a.runs.resolve(), min_m=a.min_m, max_m=a.max_m)
    text = json.dumps(report, indent=2)+'\n'
    if a.output:
        with a.output.open('x') as stream: stream.write(text)
    print(f"PASS: {report['checked_groups']} saved groups; no function evaluations repeated.")


if __name__ == '__main__': main()
