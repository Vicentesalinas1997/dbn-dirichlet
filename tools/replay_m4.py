#!/usr/bin/env python3
"""Replay one fixed m=4 candidate using preserved GP time meshes.

The GP function values are diagnostics only: the interval verifier recomputes
its own values and majorants. All new writes are confined to runs/m4_audit_20261017.
Historical evidence, reference sources and manuscript files are never edited.
"""
from pathlib import Path
import argparse,hashlib,json,os,platform,shutil,subprocess,sys,time
from datetime import datetime,timezone
from fractions import Fraction as F

repo=Path(__file__).resolve().parents[1]
run=repo/'runs/m4_audit_20261017'
old=repo/'historical/workspace/codigosfinales2/output/m3_m4_stronger_pair_audit/m4_d-4'
ref=repo/'src/reference_snapshot'
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--prepare-only',action='store_true')
args=parser.parse_args()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def now():return datetime.now(timezone.utc).isoformat()
run.mkdir(parents=True,exist_ok=True)
manifest=run/'producer_manifest.json'
if manifest.exists():
 saved=json.loads(manifest.read_text())
 for rec in saved['inputs']:
  if sha(run/rec['path'])!=rec['sha256']:raise RuntimeError(f"Changed frozen input: {rec['path']}")
else:
 (run/'code').mkdir()
 inputs=[]
 def freeze(src,dst):
  dst=run/dst;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
  inputs.append({'path':str(dst.relative_to(run)),'source':str(src.relative_to(repo)),'sha256':sha(dst)})
 for name in ('04_certify_region_a.py','05_certify_regions_bc.py','quadratic_characters.py'):
  freeze(ref/name,Path('code')/name)
 freeze(old/'selected_candidate.json',Path('selected_candidate.json'))
 for p in sorted((old/'gp_region_a_full_boundary_time').glob('*.csv')):
  freeze(p,Path('gp_region_a_full_boundary_time')/p.name)
 import flint,importlib.metadata as md
 saved={'prepared_at_utc':now(),'case':{'m':4,'d':-4,'D':'1'},'inputs':inputs,
        'python':sys.version,'python_executable':sys.executable,'python_flint':md.version('python-flint'),
        'platform':platform.platform(),'scope':'new deterministic interval replay; not proof of historical producer identity',
        'GP_values_trusted':False,'GP_mesh_reused':True,'verifier_formulas_independently_implemented':False}
 manifest.write_text(json.dumps(saved,indent=2)+'\n')
if args.prepare_only:
 print(json.dumps(saved,indent=2));raise SystemExit(0)
config=json.loads((run/'selected_candidate.json').read_text())
assert (F(config['m']),F(config['d']),F(config['t0']),F(config['y0']),F(config['D_cap']))==(4,-4,F(5031,20000),F(13,100),1)
env={k:v for k,v in os.environ.items() if not k.startswith('POLYMATH_')}
env.update(POLYMATH_CONFIG=str(run/'selected_candidate.json'),POLYMATH_OUTPUT=str(run),PYTHONUNBUFFERED='1')
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):env[key]='1'
stages=[('region_a',[sys.executable,'-u',str(run/'code/04_certify_region_a.py'),'--left-segments','4000']),
        ('regions_bc',[sys.executable,'-u',str(run/'code/05_certify_regions_bc.py')])]
state={'started_at_utc':now(),'status':'running','stages':[]}
statepath=run/'replay_state.json'
for name,cmd in stages:
 started=time.monotonic();rec={'name':name,'command':cmd,'started_at_utc':now(),'status':'running'}
 state['stages'].append(rec);statepath.write_text(json.dumps(state,indent=2)+'\n')
 print('Starting',name,flush=True)
 with (run/f'{name}.log').open('w') as out:
  p=subprocess.run(cmd,cwd=run,env=env,stdout=out,stderr=subprocess.STDOUT)
 rec.update(returncode=p.returncode,elapsed_seconds=time.monotonic()-started,finished_at_utc=now(),status='passed' if p.returncode==0 else 'failed')
 statepath.write_text(json.dumps(state,indent=2)+'\n')
 if p.returncode:
  state['status']='failed';statepath.write_text(json.dumps(state,indent=2)+'\n');raise SystemExit(p.returncode)
 print('Finished',name,'seconds',rec['elapsed_seconds'],flush=True)
cert=run/'arb_certification_m4_d-4/certificate_m4_d-4_all.json'
j=json.loads(cert.read_text())
assert j['status']=='passed'
for k in ('m','d','X','t0','y0'):assert F(str(j[k]))==F(config[k])
state.update(status='passed_saved_code_replay',finished_at_utc=now(),certificate=str(cert.relative_to(run)),certificate_sha256=sha(cert))
statepath.write_text(json.dumps(state,indent=2)+'\n')
print(json.dumps(state,indent=2))
