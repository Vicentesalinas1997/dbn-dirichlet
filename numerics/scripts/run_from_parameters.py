#!/usr/bin/env python3
"""Generate a new PARI/GP mesh and run Arb from an exact parameter choice.

Unlike replay_frozen_m400.py, this entry point needs no numerical data archive.
It does not search for parameters: choose a retained case or supply a new JSON
configuration produced by the screening/export stage.
"""
import argparse
import csv
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from reproduction_support import now, require, run_sampled_command, sha256

ROOT = Path(__file__).resolve().parents[1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument('--case-id', help='Key in inputs/paper_parameters.json')
    group.add_argument('--config', type=Path, help='Exact JSON configuration from a new search')
    p.add_argument('--output', type=Path, required=True, help='NEW experiment directory')
    p.add_argument('--gp', default='gp', help='PARI/GP executable or absolute path')
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--check-gp-only', action='store_true', help='Load/configuration check; no mesh or bound')
    mode.add_argument('--mesh-only', action='store_true', help='Generate new GP subdivisions and stop before Arb')
    a = p.parse_args()
    gp = shutil.which(a.gp)
    require(gp is not None, 'PARI/GP is required; install it or supply --gp /path/to/gp.')
    if a.case_id:
        cases = json.loads((ROOT/'inputs/paper_parameters.json').read_text())['cases']
        require(a.case_id in cases, 'Unknown case id.')
        config = cases[a.case_id]
    else:
        config = json.loads(a.config.read_text())
    out = a.output.resolve()
    require(not out.exists(), 'Output already exists; choose a new directory.')
    out.mkdir(parents=True)
    inputs = []
    def freeze(source, relative):
        target = out/relative; target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        inputs.append(dict(path=relative, sha256=sha256(target)))
    for source in sorted((ROOT/'src/verification').glob('*.py')):
        freeze(source, 'code/src/verification/'+source.name)
    for name in ['04_certify_region_a.py','05_certify_regions_bc.py','quadratic_characters.py']:
        freeze(ROOT/'src/reference_snapshot'/name, 'code/preserved_bc/'+name)
    for name in ['certify_region_a.py','run_from_parameters.py','reproduction_support.py']:
        freeze(ROOT/'scripts'/name, 'code/scripts/'+name)
    cfg = out/'input_parameters.json';cfg.write_text(json.dumps(config, indent=2)+'\n')
    inputs.append(dict(path=cfg.name, sha256=sha256(cfg)))
    candidate = out/'candidate'
    command = [sys.executable, str(ROOT/'mesh_generation/prepare.py'), '--config', str(cfg), '--output', str(candidate)]
    if a.check_gp_only: command.append('--check-only')
    try:
        subprocess.run(command, check=True)
    except Exception as error:
        (out/'run_state.json').write_text(json.dumps(dict(status='failed_preparation', failure=str(error)),indent=2)+'\n')
        raise
    for name in ['selected_candidate.json','selected_candidate.gp','region_a.gp','source/region_a_reference.gp','preparation_manifest.json']:
        path = candidate/name
        inputs.append(dict(path=str(path.relative_to(out)), sha256=sha256(path)))
    gp_version = subprocess.run([gp, '--version-short'], capture_output=True, text=True, check=True).stdout.strip()
    kind = 'new_mesh_only' if a.mesh_only else 'new_mesh_and_interval_evaluation'
    producer = dict(gp_version=gp_version, kind=kind, created_at_utc=now(),
                    parameter_source=a.case_id or 'user-supplied configuration',
                    inputs=inputs, precision_bits=256, stored_meshes_used=False,
                    GP_role='floating-point mesh generation; Arb establishes the numerical inequalities')
    (out/'producer_manifest.json').write_text(json.dumps(producer, indent=2)+'\n')
    state = dict(status='running', stages=[], started_at_utc=now())
    def save(): (out/'run_state.json').write_text(json.dumps(state, indent=2)+'\n')
    env = {k:v for k,v in os.environ.items() if not k.startswith('POLYMATH_')}
    env.update(POLYMATH_CONFIG=str(candidate/'selected_candidate.json'), POLYMATH_OUTPUT=str(candidate),
               OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', PYTHONUNBUFFERED='1')
    def stage(name, command):
        print('Starting', name, flush=True)
        record = dict(name=name, command=command, status='running');state['stages'].append(record);save()
        code, seconds, rss, samples = run_sampled_command(command, out, env, out/(name+'.log'))
        record.update(returncode=code, elapsed_seconds=seconds, sampled_peak_rss_kib=rss,
                      rss_sample_count=samples, status='passed' if code==0 else 'failed');save()
        require(code==0, f'{name} failed; inspect the log.')
        print('Finished', name, seconds, 'seconds', flush=True)
    try:
        stage('gp_mesh' if not a.check_gp_only else 'gp_load', [gp, '-f', '-q', '-s', '64000000', '--default', 'parisizemax=3000000000', str(candidate/'region_a.gp')])
        gp_log = (out/('gp_load.log' if a.check_gp_only else 'gp_mesh.log')).read_text()
        require('***   at ' not in gp_log and '***   syntax error' not in gp_log,
                'GP reported an error; inspect the log even if its process exit code was zero.')
        if a.check_gp_only:
            require('GP_LOAD_CHECK_PASS' in gp_log, 'Missing GP load-check marker.')
            state.update(status='passed_gp_load_check_only', numerical_regions_verified=False)
            return
        tag = f"m{config['m']}_d{config['d']}"
        mesh = candidate/'gp_region_a_full_boundary_time'
        require((mesh/f'summary_boundary_time_{tag}.csv').exists(), 'GP did not generate the time mesh.')
        with (candidate/'gp_region_a_left_edge'/f'left_edge_{tag}.csv').open(newline='') as f:
            segments = len(list(csv.DictReader(f)))-1
        require(segments>0, 'No left-edge subdivision was generated.')
        producer['generated_subdivisions'] = [dict(path=str(x.relative_to(out)), sha256=sha256(x))
                                             for x in sorted(candidate.glob('gp_*/*.csv'))]
        (out/'producer_manifest.json').write_text(json.dumps(producer, indent=2)+'\n')
        if a.mesh_only:
            for filename in (f'boundary_time_{tag}.csv', f'summary_boundary_time_{tag}.csv'):
                with (mesh/filename).open(newline='') as f:
                    rows = csv.reader(f)
                    next(rows, None)
                    require(bool(next(rows, None)), f'Empty GP subdivision file: {filename}.')
            state.update(status='mesh_generated', numerical_regions_verified=False,
                         producer_manifest_sha256=sha256(out/'producer_manifest.json'))
            return
        stage('region_a', [sys.executable, str(out/'code/scripts/certify_region_a.py'),
                          '--config', str(candidate/'selected_candidate.json'), '--output', str(candidate),
                          '--mesh-dir', str(mesh), '--left-segments', str(segments), '--precision', '256'])
        stage('regions_bc', [sys.executable, str(out/'code/preserved_bc/05_certify_regions_bc.py')])
        program = ('import sys; from pathlib import Path; from flint import ctx; ctx.prec=256; '
                   'sys.path.insert(0,str(Path.cwd()/"code")); '
                   'from src.verification.composition import compose; '
                   'compose(Path.cwd(),"candidate","candidate")')
        stage('composition', [sys.executable, '-c', program])
        cert = out/'combined_certificate.json'; result = json.loads(cert.read_text())
        require(result['status']=='passed_numerical_regions', 'Composition did not pass.')
        state.update(status='passed_numerical_regions', certificate=cert.name, certificate_sha256=sha256(cert),
                     producer_manifest_sha256=sha256(out/'producer_manifest.json'),
                     effective_precision_bits={'region_a':result['region_a_precision_bits'],
                                               'regions_bc':result['regions_bc_precision_bits']})
    except Exception as error:
        state.update(status='failed', failure=str(error));raise
    finally:
        state['finished_at_utc']=now();save()


if __name__=='__main__':main()
