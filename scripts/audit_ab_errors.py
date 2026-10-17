#!/usr/bin/env python3
"""Check maintained AB kernels against frozen programs and the removable limit.

The report is a formula correspondence and regression check, not a new
zero-free certificate or an interval proof of global monotonicity.
"""
from pathlib import Path
import argparse
import hashlib
import importlib
import json
import os
import re
import shutil
import subprocess
import sys
from flint import arb,ctx

repo = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--gp',type=Path,help='Optional PARI/GP executable; otherwise use PATH or the local app')
args = parser.parse_args()
sys.path.insert(0,str(repo/'src'))
sys.path.insert(0,str(repo/'src/reference_snapshot'))
from verification.ab_errors import ab_uniform,ab_finite,ab_stripe,integral_factor

out = repo/'audit/formulas/ab'
out.mkdir(parents=True,exist_ok=True)
checks = []

def record(name,passed,**data):
    checks.append({'check':name,'passed':bool(passed),**data})

def hash_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

for m,d in ((4,-4),(7,-7)):
    config_path = repo/'cases'/f'm{m:03d}_d{d:04d}.json'
    cfg = json.loads(config_path.read_text())
    os.environ['POLYMATH_CONFIG'] = str(config_path)
    os.environ['POLYMATH_OUTPUT'] = str(out/'unused_outputs')
    for name in ('05_certify_regions_bc','04_certify_region_a'):
        sys.modules.pop(name,None)
    old_a = importlib.import_module('04_certify_region_a')
    old_bc = importlib.import_module('05_certify_regions_bc')
    ctx.prec = 256
    x,y,t = map(arb,(cfg['X'],cfg['y0'],cfg['t0']))
    for cap in ('1','3/4'):
        new = ab_uniform(m,x,y,t,cap)
        old = old_a.error_ab_uniform(x,y,t,arb(cap))
        record(f'uniform_m{m}_D{cap}',new.overlaps(old),maintained=str(new),reference=str(old))
        # A small fixed N is sufficient for algebraic correspondence. A full
        # nmax=3989 comparison is also made at the retained D=1 point.
        nmax = 3989 if cap=='1' else 64
        tables = old_bc.Tables(nmax,t,y)
        new = ab_finite(m,x,y,t,nmax,cap)
        original_cap = old_bc.D_CAP
        old_bc.D_CAP = arb(cap)
        old = old_bc.error_ab_finite(tables,x,y,t,nmax)
        old_bc.D_CAP = original_cap
        record(f'finite_m{m}_D{cap}_N{nmax}',new.overlaps(old),maintained=str(new),reference=str(old))
    for start in (arb(0),t/2):
        new = ab_stripe(m,x,y,start,t,3989,1)
        old = old_a.error_ab_cell(x,y,start,t,3989)
        record(f'stripe_m{m}_start_{start}',new.overlaps(old),maintained=str(new),reference=str(old))
    # A genuine boundary case of the stated domain, absent from the selected
    # proof calls: y=1,t=0 makes the old quotient exactly 0/0.
    old_limit = old_a.error_ab_uniform(x,arb(1),arb(0),arb(1))
    new_limit = ab_uniform(m,x,1,0,1)
    q = m*x/(4*arb.pi())
    expected = ((arb(m).log()/2250+arb('1.3'))/(x-arb('2.5'))).expm1()
    expected *= (1+(arb('0.002')+arb(m).log()/3800).exp())*(1+q.sqrt().log())
    record(f'removable_limit_m{m}',new_limit.is_finite() and new_limit.overlaps(expected),
           maintained=str(new_limit),explicit_limit=str(expected),reference_is_finite=old_limit.is_finite())

# The integral factor also has an elementary check at theta=1 and must stay
# finite for a ball containing theta=0. These test the numerical boundary,
# not just agreement with a second copy of the same formula.
delta = arb(17)
record('integral_theta_zero',integral_factor(delta,0).overlaps(1+delta.log()))
record('integral_theta_one',integral_factor(delta,1).overlaps(delta))
record('integral_theta_crossing_zero',integral_factor(delta,arb('0 +/- 1e-20')).is_finite())

# GP comparisons are floating-point diagnostics. Load the unmodified
# numerical functions, disabling all expensive run switches in a new file.
gp_source = (repo/'src/reference_snapshot/03_region_a.gp').read_text()
gp_dir = out/'gp_diagnostic'
gp_dir.mkdir(exist_ok=True)
working = re.sub(r'^CODE_OUTPUT_ROOT = .*?;$',
                 'CODE_OUTPUT_ROOT = '+json.dumps(str(gp_dir))+';',gp_source,flags=re.M)
for name in ('RUN_LEFT_EDGE_CHECK','RUN_FULL_BOUNDARY_TIME_CHECK','RUN_ERROR_SCAN','RUN_RIEMANN_SIEGEL_COMPARISONS'):
    working = re.sub(r'^'+name+r' = [01];$',name+' = 0;',working,flags=re.M)
cfg = json.loads((repo/'cases/m004_d-004.json').read_text())
(gp_dir/'selected_candidate.gp').write_text('\n'.join(f'{k} = {cfg[k]};' for k in ('m','d','X','y0','t0'))+'\nD_CAP=1;\nREGION_A_MOVING=1;\n')
for m,d in ((4,-4),(7,-7)):
    cfg = json.loads((repo/'cases'/f'm{m:03d}_d{d:04d}.json').read_text())
    working += f'\nprint("AB_GP_UNIFORM_{m}=",eAB_uniform_bound({cfg["X"]},{cfg["y0"]},{cfg["t0"]},{m}));\n'
    working += f'print("AB_GP_STRIPE_{m}=",eAB_cell_bound({cfg["X"]},{cfg["y0"]},({cfg["t0"]})/2,{cfg["t0"]},{m},3989));\n'
program = gp_dir/'compare_ab.gp'
program.write_text(working)
gp = args.gp or Path(shutil.which('gp') or '/Applications/PariGP.app/Contents/Resources/bin/gp')
gp_status = 'not_run_GP_executable_unavailable'
gp_version = None
if gp.exists():
    gp_version = subprocess.run([str(gp),'--version-short'],capture_output=True,text=True,check=True).stdout.strip()
    p = subprocess.run([str(gp),'-q','-f'],input='\\r "'+str(program)+'"\nquit\n',capture_output=True,text=True,timeout=120)
    (gp_dir/'stdout.txt').write_text(p.stdout)
    (gp_dir/'stderr.txt').write_text(p.stderr)
    values = dict(re.findall(r'^(AB_GP_\w+)=([^\n]+)$',p.stdout,re.M))
    record('GP_diagnostic_execution',p.returncode==0 and len(values)==4,returncode=p.returncode)
    for m,d in ((4,-4),(7,-7)):
        cfg = json.loads((repo/'cases'/f'm{m:03d}_d{d:04d}.json').read_text())
        x,y,t = map(arb,(cfg['X'],cfg['y0'],cfg['t0']))
        # GP prints decimal approximations, not intervals. Enclose the print
        # rounding only for this regression comparison; no certificate follows.
        printed = arb(values[f'AB_GP_UNIFORM_{m}'].replace(' ', '').replace('E','e'))+arb('0 +/- 1e-70')
        record(f'GP_uniform_D1_matches_m{m}',printed.overlaps(ab_uniform(m,x,y,t,1)),GP_approximation=values[f'AB_GP_UNIFORM_{m}'])
        coarse = arb(values[f'AB_GP_STRIPE_{m}'].replace(' ', '').replace('E','e'))
        sharp = ab_stripe(m,x,y,t/2,t,3989,1)
        record(f'GP_conservative_H_m{m}',coarse>sharp,GP_approximation=str(coarse),Arb_corner_bound=str(sharp))
    gp_status = 'executed_float_diagnostics_only'

files = ['src/verification/ab_errors.py','scripts/audit_ab_errors.py',
         'src/reference_snapshot/03_region_a.gp','src/reference_snapshot/04_certify_region_a.py',
         'src/reference_snapshot/05_certify_regions_bc.py','cases/m004_d-004.json','cases/m007_d-007.json']
report = {'status':'passed' if all(item['passed'] for item in checks) else 'failed',
          'scope':'AB formula correspondence and numerical boundary checks; not a zero-free-region certification',
          'precision_bits':ctx.prec,'GP_status':gp_status,'GP_version':gp_version,'checks':checks,
          'global_monotonicity_proved_by_numeric_sampling':False,
          'existing_certificates_modified':False,'maintained_kernels_integrated_into_historical_verifiers':False,
          'sources':[{'path':name,'sha256':hash_file(repo/name)} for name in files]}
(out/'checks.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'failed':[x['check'] for x in checks if not x['passed']]},indent=2))
raise SystemExit(0 if report['status']=='passed' else 1)
