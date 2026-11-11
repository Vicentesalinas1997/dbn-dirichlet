#!/usr/bin/env python3
"""Read-only integrity and stored-margin check for a newly generated experiment."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

from flint import arb, ctx
from reproduction_support import require, sha256


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.verification.composition import compose


def check_run(run):
    """Check saved enclosures and coverage; never evaluate the finite sums."""
    run = Path(run).resolve(strict=True)
    ctx.prec = 256
    def read(path):return json.loads(path.read_text())
    state = read(run/'run_state.json')
    require(state['status']=='passed_numerical_regions', 'This experiment has not passed the numerical regions.')
    stages = state['stages']
    require([s['name'] for s in stages]==['gp_mesh','region_a','regions_bc','composition'], 'Unexpected stage sequence.')
    require(all(s['status']=='passed' and s['returncode']==0 for s in stages), 'A stage failed.')
    manifest_path = run/'producer_manifest.json'
    require(sha256(manifest_path)==state['producer_manifest_sha256'], 'Producer manifest changed.')
    producer = read(manifest_path)
    for item in producer['inputs']+producer['generated_subdivisions']:
        path = (run/item['path']).resolve(strict=True)
        require(run in path.parents and sha256(path)==item['sha256'], 'Input/subdivision hash mismatch: '+item['path'])
    path = run/state['certificate']
    require(sha256(path)==state['certificate_sha256'], 'Combined certificate changed.')
    cert = read(path)
    require(cert['status']=='passed_numerical_regions', 'Combined status is not passed.')
    require(cert['region_a_precision_bits']==cert['regions_bc_precision_bits']==256, 'Precision mismatch.')
    config = read(run/'candidate/selected_candidate.json')
    require(config == read(run/'input_parameters.json'), 'Candidate and exact input configurations differ.')
    for key in ['m','d','X','t0','y0']:
        require(Fraction(str(cert[key]))==Fraction(str(config[key])), 'Parameter mismatch: '+key)
    q = Fraction(config['y0'])**2+2*Fraction(config['t0'])
    require(Fraction(cert['q'])==q and Fraction(cert['lambda_pair'])==q/2, 'Bound identity failed.')
    for key in ['region_a_minimum_margin','region_b_minimum_bottom_margin','region_c_margin']:
        require(arb(cert[key])>0, 'Stored margin is not positive: '+key)
    for item in cert['components'].values():
        path = (run/item['path']).resolve(strict=True)
        require(run in path.parents and sha256(path)==item['sha256'], 'Component hash mismatch: '+item['path'])
    # Recheck all components, left-edge domain, contiguous finite blocks,
    # tail conditions and cap inclusion using their stored interval values.
    # The optional write=False leaves every original file untouched.
    recomposed = compose(run, 'candidate', 'candidate', write=False)
    require(recomposed == cert, 'Stored composition does not match the component records.')
    return dict(status='passed', check_kind='saved_record_validation',
                recomputed_intervals=False, composition_rechecked=True,
                lambda_pair=cert['lambda_pair'], caps=cert['caps'],
                source_certificate_sha256=state['certificate_sha256'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    args = parser.parse_args()
    print(json.dumps(check_run(args.run), indent=2))


if __name__=='__main__':main()
