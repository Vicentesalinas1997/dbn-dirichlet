#!/usr/bin/env python3
"""Check type-C formulas, constants and correspondence to preserved programs.

This audit does not rerun complete zero-free regions or independently prove
the upstream contour and Riemann--Siegel coefficient/remainder theorems.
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
from flint import acb,arb,ctx

repo = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--gp',type=Path,help='Optional PARI/GP executable')
args = parser.parse_args()
sys.path.insert(0,str(repo/'src'))
sys.path.insert(0,str(repo/'src/reference_snapshot'))
from verification.c_errors import (c_pointwise,c_uniform,c_time_cell,
                                    leading_coefficient_bound,phase_sum,totient,_factors)

out = repo/'audit/formulas/c'
out.mkdir(parents=True,exist_ok=True)
checks = []

def record(name,condition,**data):
    checks.append({'check':name,'passed':bool(condition),**data})

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def expanded_remainder_bound(m,x,y,t):
    """Independent assembly of the two explicit sigma-error terms."""
    pi = arb.pi()
    den = x/2-arb(5)/4
    tp = x/2+pi*t/8
    v = (tp/arb('7.49')).sqrt()-arb(3)/2
    B = leading_coefficient_bound(m)
    contributions = []
    for sigma in ((1+y)/2,(1-y)/2):
        eps = B*((12*sigma*sigma+13)/(24*den)).expm1()
        eps += 2*totient(m)/(5*v)*(arb(9)/4*arb(9)**sigma
                                  +arb(5)/4*arb(2)**(-sigma))*(2/den).exp()
        contributions.append(eps)
    prefactor = _factors(m,x,y,t)[2]
    return prefactor*(2*B+sum(contributions,arb(0)))


ctx.prec = 256
pi = arb.pi()
record('Euler_decimal_is_upper',arb('0.577215664901533')>arb.const_euler())
record('V_positive_at_minimum_x_t',(arb(240)/arb('7.49')).sqrt()-arb('1.5')>0)
record('ordinate_monotonicity_power_dominates_S',arb(360)/pi>81)
record('ordinate_monotonicity_lambda_bound',1/(2*(arb(240)-arb('1.25')))<arb(3).log())
# Constants for the analytic coarse-bound argument in the manuscript.
A0 = 1/(2*arb(2).sqrt())+(1+(2*pi).log()/2+arb.const_euler()/2+arb(2).log())/pi
record('A0_bracket',A0>arb('1.2768728') and A0<arb('1.276873'),A0=str(A0))
small = (pi/12).exp()*(arb(8).log()/(2*pi)+A0+arb('1e-9'))
record('C0_small_conductor_scalar',small<arb('2.089'),upper=str(small))
derivative_sign_at_8 = 16-pi*pi*(arb(8).log()/(2*pi)+A0+arb('1e-9'))
record('C0_large_conductor_monotonicity_start',derivative_sign_at_8>arb('0.131'),margin=str(derivative_sign_at_8))
large = (pi/(4*400000)).exp()*(arb(400000).log()/(2*pi)+A0+arb('1e-9'))
record('C0_400000_scalar',large<arb('3.32986') and large<arb('3.33'),upper=str(large))
tail_at_3 = arb(2).sqrt()*(-6*pi).exp()/(2*pi*pi*arb(3).sqrt())
record('C0_exponential_tail_scalar',tail_at_3<arb('1e-9'),upper=str(tail_at_3))

# Compare the finite C0 majorant with the logarithmic one for small examples.
# This does not evaluate C0(p) itself or claim a uniform numerical grid proof.
for m in (3,4,5,7,8,11):
    total = arb(0)
    for j in range(m):
        a = arb(j)+arb('1/2')
        z = 2*pi*a*a/m
        total += arb(m).sqrt()/(2*arb(2).sqrt()*a)*z.sqrt().erf()+z.expint(1)/2
    finite = (pi/(4*m)).exp()*(totient(m)/(2*(arb(2)*m).sqrt())+2*arb(2).sqrt()/pi*total)
    logbound = leading_coefficient_bound(m)
    coarse = leading_coefficient_bound(m,'coarse')
    record(f'C0_finite_log_coarse_m{m}',finite<logbound and logbound<coarse,
           finite_bound=str(finite),logarithmic_bound=str(logbound),coarse_bound=str(coarse))

for m,d in ((4,-4),(7,-7)):
    cfg_path = repo/'cases'/f'm{m:03d}_d{d:04d}.json'
    cfg = json.loads(cfg_path.read_text())
    os.environ['POLYMATH_CONFIG'] = str(cfg_path)
    os.environ['POLYMATH_OUTPUT'] = str(out/'unused_outputs')
    for name in ('05_certify_regions_bc','04_certify_region_a'):
        sys.modules.pop(name,None)
    old_a = importlib.import_module('04_certify_region_a')
    old_bc = importlib.import_module('05_certify_regions_bc')
    ctx.prec = 256
    x,y,t = map(arb,(cfg['X'],cfg['y0'],cfg['t0']))
    record(f'C0_log_reference_m{m}',leading_coefficient_bound(m).overlaps(old_a.bstar_upper()))
    record(f'C_pointwise_coarse_reference_m{m}',c_pointwise(m,x,y,t,'coarse').overlaps(old_bc.error_c_coarse(x,y,t)))
    for cap in ('1','3/4'):
        for tt in (arb(0),t):
            new = c_uniform(m,x,y,tt,cap)
            old = old_a.error_c_uniform_y(x,y,tt,arb(cap))
            record(f'C_envelope_reference_m{m}_D{cap}_t{tt}',new.overlaps(old),maintained=str(new),reference=str(old))
        # Use the lowest moving ordinate at the end, and earliest time at 0.
        end = t/2
        ymin = (y*y+2*(t-end)).sqrt()
        bound = c_time_cell(m,x,ymin,arb(0),end,cap)
        maximum_diagnostic = arb(0)
        for tt in (arb(0),end/2,end):
            lower = (y*y+2*(t-tt)).sqrt()
            upper = (arb(cap)**2-2*tt).sqrt()
            for yy in (lower,(lower+upper)/2,upper):
                point = c_pointwise(m,x,yy,tt)
                record(f'C_time_cell_encloses_control_m{m}_D{cap}',bound>point)
                maximum_diagnostic = maximum_diagnostic.max(point)
        record(f'C_time_cell_summary_m{m}_D{cap}',bound>maximum_diagnostic,
               cell_upper_bound=str(bound),maximum_control_value=str(maximum_diagnostic))

for m in (3,4,7,400000):
    for x_text in ('480','10000'):
        x = arb(x_text)
        for y_text in ('0','3/4','1'):
            y = arb(y_text)
            for t_text in ('0','1/2'):
                t = arb(t_text)
                direct = expanded_remainder_bound(m,x,y,t)
                compact = c_pointwise(m,x,y,t)
                record(f'sigma_assembly_m{m}_x{x_text}_y{y_text}_t{t_text}',direct.overlaps(compact))
                # Independently evaluate the explicit M0/Mt logarithms for
                # both parities, including the lower boundary x=480.
                tp = x/2+pi*t/8
                splus = acb((1+y)/2,-x/2)
                bound = _factors(m,x,y,t)[2]
                for parity in (0,1):
                    def log_M0(s):
                        z = (s+parity)/2
                        return z*(arb(m)/pi).log()+(2*pi).log()/2+(z-arb('1/2'))*z.log()-z
                    alpha = ((m*(splus+parity)/(2*pi)).log()-1/(splus+parity))/2
                    log_exact = t*pi*pi/64+(log_M0(acb(0,tp))-log_M0(splus)-t*alpha*alpha/4).real
                    record(f'prefactor_m{m}_a{parity}_x{x_text}_y{y_text}_t{t_text}',bound.log()>log_exact)

# GP evaluates floating-point diagnostics only, not interval certificates.
gp = args.gp or Path(shutil.which('gp') or '/Applications/PariGP.app/Contents/Resources/bin/gp')
gp_status,gp_version = 'not_run_GP_executable_unavailable',None
if gp.exists():
    gp_version = subprocess.run([str(gp),'--version-short'],capture_output=True,text=True,check=True).stdout.strip()
    gp_dir = out/'gp_diagnostic';gp_dir.mkdir(exist_ok=True)
    source = (repo/'src/reference_snapshot/03_region_a.gp').read_text()
    source = re.sub(r'^CODE_OUTPUT_ROOT = .*?;$','CODE_OUTPUT_ROOT = '+json.dumps(str(gp_dir))+';',source,flags=re.M)
    for switch in ('RUN_LEFT_EDGE_CHECK','RUN_FULL_BOUNDARY_TIME_CHECK','RUN_ERROR_SCAN','RUN_RIEMANN_SIEGEL_COMPARISONS'):
        source = re.sub(r'^'+switch+r' = [01];$',switch+' = 0;',source,flags=re.M)
    (gp_dir/'selected_candidate.gp').write_text('m=4; d=-4; X=49999509.074627399444580; y0=13/100; t0=5031/20000; D_CAP=1; REGION_A_MOVING=1;\n')
    for m,d in ((4,-4),(7,-7)):
        cfg = json.loads((repo/'cases'/f'm{m:03d}_d{d:04d}.json').read_text())
        source += f'\nprint("C_GP_{m}=",eC_uniform_y_bound({cfg["X"]},{cfg["y0"]},{cfg["t0"]},{m}));\n'
    program = gp_dir/'compare_c.gp';program.write_text(source)
    p = subprocess.run([str(gp),'-q','-f'],input='\\r "'+str(program)+'"\nquit\n',capture_output=True,text=True,timeout=120)
    (gp_dir/'stdout.txt').write_text(p.stdout);(gp_dir/'stderr.txt').write_text(p.stderr)
    values = dict(re.findall(r'^(C_GP_\d+)=([^\n]+)$',p.stdout,re.M))
    record('GP_C_diagnostic_execution',p.returncode==0 and len(values)==2)
    for m,d in ((4,-4),(7,-7)):
        cfg = json.loads((repo/'cases'/f'm{m:03d}_d{d:04d}.json').read_text())
        printed = arb(values[f'C_GP_{m}'].replace(' ','').replace('E','e'))+arb('0 +/- 1e-65')
        reference = c_uniform(m,cfg['X'],cfg['y0'],cfg['t0'],1)
        record(f'GP_C_matches_D1_m{m}',printed.overlaps(reference),GP_approximation=values[f'C_GP_{m}'],Arb_value=str(reference))
    gp_status = 'executed_float_diagnostics_only'

files = ['src/verification/c_errors.py','src/verification/ab_errors.py','scripts/audit_c_errors.py',
         'src/reference_snapshot/03_region_a.gp','src/reference_snapshot/04_certify_region_a.py',
         'src/reference_snapshot/05_certify_regions_bc.py','cases/m004_d-004.json','cases/m007_d-007.json']
report = {'status':'passed' if all(x['passed'] for x in checks) else 'failed',
          'scope':'type-C algebra, scalar constants, local program correspondence and diagnostic controls',
          'upstream_contour_theorems_independently_certified':False,'full_zero_free_regions_rerun':False,
          'monotonicity_proved_by_point_sampling':False,'historical_certificates_modified':False,
          'maintained_kernels_integrated_into_historical_verifiers':False,
          'GP_status':gp_status,'GP_version':gp_version,'precision_bits':ctx.prec,'checks':checks,
          'sources':[{'path':name,'sha256':digest(repo/name)} for name in files]}
(out/'checks.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'failed':[x['check'] for x in checks if not x['passed']]},indent=2))
raise SystemExit(0 if report['status']=='passed' else 1)
