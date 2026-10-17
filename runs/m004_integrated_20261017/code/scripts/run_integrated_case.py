#!/usr/bin/env python3
"""Freeze and run the maintained region-(a) verifier, then the preserved b/c verifier.

This first integration supports the documented m=4 direct case and d=-7
parent-box composition. It does not certify every retained historical case.
"""
from pathlib import Path
import argparse
from datetime import datetime,timezone
import hashlib
import importlib.metadata
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time

repo = Path(__file__).resolve().parents[1]

def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def now():return datetime.now(timezone.utc).isoformat()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case',choices=('m4','m7'),required=True)
    parser.add_argument('--run-name',required=True,help='New folder under runs/; never overwrites a run.')
    parser.add_argument('--prepare-only',action='store_true')
    parser.add_argument('--execute-prepared',action='store_true',help='Check frozen hashes and execute an unstarted preparation.')
    args = parser.parse_args()
    if args.prepare_only and args.execute_prepared:parser.error('Incompatible preparation modes.')
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]{0,95}',args.run_name):parser.error('Invalid run name.')
    run = repo/'runs'/args.run_name
    manifest_path = run/'producer_manifest.json'
    if args.execute_prepared:
        manifest = json.loads(manifest_path.read_text())
        if manifest['case']!=args.case:raise ValueError('Prepared case differs.')
        if (run/'run_state.json').exists():raise FileExistsError('A started run is never silently resumed.')
        for item in manifest['inputs']:
            if digest(run/item['path'])!=item['sha256']:raise RuntimeError('Changed frozen input: '+item['path'])
    else:
        run.mkdir(parents=True,exist_ok=False)
        inputs = []
        def freeze(source,relative):
            target = run/relative
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source,target)
            inputs.append({'path':relative,'source':str(source.relative_to(repo)),'sha256':digest(target)})
        for source in sorted((repo/'src/verification').glob('*.py')):
            freeze(source,'code/src/verification/'+source.name)
        for name in ('certify_region_a.py','run_integrated_case.py','audit_region_a_integration.py'):
            freeze(repo/'scripts'/name,'code/scripts/'+name)
        for name in ('04_certify_region_a.py','05_certify_regions_bc.py','quadratic_characters.py'):
            freeze(repo/'src/reference_snapshot'/name,'code/preserved_bc/'+name)
        m = 4 if args.case=='m4' else 7
        previous = repo/'runs'/f'm{m}_audit_20261017'
        if m==4:
            freeze(previous/'selected_candidate.json','candidate/selected_candidate.json')
            mesh = previous/'gp_region_a_full_boundary_time'
            dest = 'candidate'
        else:
            for folder in ('parent','candidate'):
                freeze(previous/folder/'selected_candidate.json',folder+'/selected_candidate.json')
            mesh,dest = previous/'parent/gp_region_a_full_boundary_time','parent'
        for name in (f'boundary_time_m{m}_d{-m}.csv',f'summary_boundary_time_m{m}_d{-m}.csv'):
            freeze(mesh/name,dest+'/gp_region_a_full_boundary_time/'+name)
        manifest = {'prepared_at_utc':now(),'case':args.case,'inputs':inputs,'python':sys.version,
            'python_executable':sys.executable,'platform':platform.platform(),
            'python_flint':importlib.metadata.version('python-flint'),'numpy':importlib.metadata.version('numpy'),
            'GP_mesh_reused':True,'GP_values_trusted':False,'region_a_implementation':'maintained reviewed kernels',
            'regions_bc_implementation':'preserved source, freshly executed',
            'upstream_analytic_formula_audit_complete':False,'requested_precision_bits':256,'threads':1}
        manifest_path.write_text(json.dumps(manifest,indent=2)+'\n')
    if args.prepare_only:
        print('Frozen preparation:',manifest_path)
        return
    m = 4 if args.case=='m4' else 7
    state = {'status':'running','started_at_utc':now(),'producer_manifest_sha256':digest(manifest_path),'stages':[]}
    state_path = run/'run_state.json'
    def execute(name,command,folder):
        env = {k:v for k,v in os.environ.items() if not k.startswith('POLYMATH_')}
        for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):env[key]='1'
        output = run/folder
        env.update(POLYMATH_CONFIG=str(output/'selected_candidate.json'),POLYMATH_OUTPUT=str(output),PYTHONUNBUFFERED='1')
        item = {'name':name,'command':command,'status':'running','started_at_utc':now()}
        state['stages'].append(item)
        state_path.write_text(json.dumps(state,indent=2)+'\n')
        print('Starting',name,flush=True)
        start = time.monotonic()
        with (run/(name+'.log')).open('x') as stream:
            result = subprocess.run(command,cwd=run,env=env,stdout=stream,stderr=subprocess.STDOUT)
        item.update(status='passed' if result.returncode==0 else 'failed',returncode=result.returncode,
                    elapsed_seconds=time.monotonic()-start,finished_at_utc=now())
        state_path.write_text(json.dumps(state,indent=2)+'\n')
        if result.returncode:raise RuntimeError('Numerical stage failed: '+name+'; inspect its log.')
        print('Finished',name,flush=True)
    verifier = [sys.executable,'-u',str(run/'code/scripts/certify_region_a.py')]
    parent_folder = 'candidate' if m==4 else 'parent'
    folder = run/parent_folder
    command = verifier+['--config',str(folder/'selected_candidate.json'),'--output',str(folder),
                        '--mesh-dir',str(folder/'gp_region_a_full_boundary_time')]
    if m==4:command += ['--left-segments','4000']
    try:
        execute('region_a',command,parent_folder)
        if m==7:
            folder = run/'candidate'
            execute('full_left_edge',verifier+['--config',str(folder/'selected_candidate.json'),
                    '--output',str(folder),'--left-segments','722'],'candidate')
        execute('regions_bc',[sys.executable,'-u',str(run/'code/preserved_bc/05_certify_regions_bc.py')],'candidate')
        sys.path.insert(0,str(run/'code'))
        from flint import ctx
        ctx.prec = 256
        from src.verification.composition import compose
        certificate = compose(run,parent_folder,'candidate')
        state.update(status='passed_numerical_regions',certificate=certificate.name,certificate_sha256=digest(certificate))
    except Exception as error:
        state.update(status='failed',failure=str(error))
        raise
    finally:
        state['finished_at_utc'] = now()
        state_path.write_text(json.dumps(state,indent=2)+'\n')
    print('Combined certificate:',certificate,flush=True)

if __name__=='__main__':main()
