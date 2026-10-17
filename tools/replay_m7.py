#!/usr/bin/env python3
"""Replay the fixed-box parent and the separate b/c child for d=-7.

Only the time mesh is reused. Function values and error bounds are recomputed
by the frozen interval programs. No historical output is overwritten.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.metadata
import json
import os
import platform
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone

repo = Path(__file__).resolve().parents[1]
run = repo / 'runs/m7_audit_20261017'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--prepare-only', action='store_true')
args = parser.parse_args()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def now():
    return datetime.now(timezone.utc).isoformat()

run.mkdir(parents=True, exist_ok=True)
manifest_path = run / 'producer_manifest.json'
if manifest_path.exists():
    manifest = json.loads(manifest_path.read_text())
    for record in manifest['inputs']:
        if sha(run / record['path']) != record['sha256']:
            raise RuntimeError('Changed frozen input: ' + record['path'])
else:
    inputs = []
    def freeze(source, relative):
        dest = run / relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
        inputs.append({'path':relative, 'source':str(source.relative_to(repo)), 'sha256':sha(dest)})
    for name in ('04_certify_region_a.py', '05_certify_regions_bc.py', 'quadratic_characters.py'):
        freeze(repo / 'src/reference_snapshot' / name, 'code/' + name)
    freeze(repo / 'cases/m007_d-007_parent.json', 'parent/selected_candidate.json')
    freeze(repo / 'cases/m007_d-007.json', 'candidate/selected_candidate.json')
    mesh = repo / 'historical/workspace/codigosfinales2/output/gp_region_a_full_boundary_time'
    for name in ('boundary_time_m7_d-7.csv', 'summary_boundary_time_m7_d-7.csv'):
        freeze(mesh / name, 'parent/gp_region_a_full_boundary_time/' + name)
    manifest = {'prepared_at_utc':now(), 'case':{'m':7,'d':-7}, 'inputs':inputs,
                'python':sys.version, 'python_executable':sys.executable, 'platform':platform.platform(),
                'python_flint':importlib.metadata.version('python-flint'),
                'numpy':importlib.metadata.version('numpy'),
                'GP_mesh_reused':True, 'GP_values_trusted':False,
                'historical_producer_identity_established':False,
                'verifier_formulas_independently_implemented':False}
    manifest_path.write_text(json.dumps(manifest, indent=2) + '\n')
if args.prepare_only:
    print('Prepared m=7 inputs:', manifest_path)
    raise SystemExit(0)

state_path = run / 'replay_state.json'
if state_path.exists():
    previous = json.loads(state_path.read_text())
    if previous['status'] == 'passed_saved_code_replay':
        if sha(run / previous['certificate']) != previous['certificate_sha256']:
            raise RuntimeError('Completed composition has changed.')
        print('Completed replay retained:', state_path)
        raise SystemExit(0)

stages = [
    ('parent_region_a','parent','04_certify_region_a.py',['--boundary-only']),
    ('candidate_left_edge','candidate','04_certify_region_a.py',['--full-left-only']),
    ('candidate_regions_bc','candidate','05_certify_regions_bc.py',[]),
]
state = {'status':'running','started_at_utc':now(),'stages':[]}
for name, folder, program, options in stages:
    env = {k:v for k,v in os.environ.items() if not k.startswith('POLYMATH_')}
    dest = run / folder
    env.update(POLYMATH_CONFIG=str(dest / 'selected_candidate.json'), POLYMATH_OUTPUT=str(dest), PYTHONUNBUFFERED='1')
    for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):
        env[key] = '1'
    command = [sys.executable, '-u', str(run / 'code' / program)] + options
    rec = {'name':name,'command':command,'status':'running','started_at_utc':now()}
    state['stages'].append(rec)
    state_path.write_text(json.dumps(state, indent=2) + '\n')
    print('Starting', name, flush=True)
    start = time.monotonic()
    with (run / (name + '.log')).open('w') as log:
        process = subprocess.run(command, cwd=run, env=env, stdout=log, stderr=subprocess.STDOUT)
    rec.update(status='passed' if process.returncode == 0 else 'failed',returncode=process.returncode,
               elapsed_seconds=time.monotonic()-start,finished_at_utc=now())
    state_path.write_text(json.dumps(state, indent=2) + '\n')
    if process.returncode:
        state['status'] = 'failed'
        state_path.write_text(json.dumps(state, indent=2) + '\n')
        raise SystemExit(process.returncode)
    print('Finished',name,flush=True)

# The coverage auditor checks exact tuples, domain inclusion, all time cells,
# the full left edge and consecutive M blocks before writing the composition.
command = [sys.executable, str(repo / 'tools/audit_m7_coverage.py')]
result = subprocess.run(command, cwd=repo)
if result.returncode:
    state['status'] = 'coverage_failed'
else:
    cert = run / 'composed_certificate.json'
    state.update(status='passed_saved_code_replay',certificate=cert.name,certificate_sha256=sha(cert))
state['finished_at_utc'] = now()
state_path.write_text(json.dumps(state, indent=2) + '\n')
raise SystemExit(result.returncode)
