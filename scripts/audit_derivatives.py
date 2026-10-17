#!/usr/bin/env python3
"""Audit fixed-M derivatives, interpolation and saved truncation geometry.

Analytic reasoning is documented separately. Control points do not prove
global inequalities; series checks independently differentiate the finite
polynomial, not the underlying heat integral. No proof certificate is changed.
"""
from pathlib import Path
import csv
import hashlib
import importlib
import json
import os
import re
import shutil
import subprocess
import sys
from flint import arb,acb,acb_series,ctx

repo = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(repo/'src'))
sys.path.insert(0,str(repo/'src/reference_snapshot'))
from verification.derivatives import (derivative_bounds_box,boundary_speed,
    spatial_interpolation_bound,temporal_interpolation_bound,
    certified_truncation_range,active_stripes)
from quadratic_characters import character_values

ctx.prec = 256
out = repo/'audit/formulas/derivatives'
out.mkdir(parents=True,exist_ok=True)
checks = []

def record(name,flag,**data):
    checks.append({'check':name,'passed':bool(flag),**data})

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def alpha(s,m,a):
    return ((m*(s+a)/(2*arb.pi())).log()-1/(s+a))/2

def alpha_prime(s,a):
    return 1/(2*(s+a))+1/(2*(s+a)**2)

def log_m0(s,m,a):
    w=(s+a)/2
    return (2*arb.pi()).log()/2+w*(arb(m)/arb.pi()).log()+(w-arb('1/2'))*w.log()-w

def finite_function(z,t,m,d,nmax):
    a=0 if d>0 else 1
    sp,sm=(1-acb(0,1)*z)/2,(1+acb(0,1)*z)/2
    ap,am=alpha(sp,m,a),alpha(sm,m,a)
    gamma=(log_m0(sm,m,a)-log_m0(sp,m,a)+t*(am*am-ap*ap)/4).exp()
    ps,ms=sp+t*ap/2,sm+t*am/2
    values=character_values(d,nmax)
    first,second=0,0
    for n,chi in enumerate(values,start=1):
        if not chi:continue
        ln=arb(n).log()
        first+=int(chi)*(t*ln*ln/4-ps*ln).exp()
        second+=int(chi)*(t*ln*ln/4-ms*ln).exp()
    return first+gamma*second

def exact_finite_derivatives(m,d,x,y,t,nmax):
    a=0 if d>0 else 1
    sp,sm=acb((1+y)/2,-x/2),acb((1-y)/2,x/2)
    ap,am=alpha(sp,m,a),alpha(sm,m,a)
    app,amp=alpha_prime(sp,a),alpha_prime(sm,a)
    gamma=(log_m0(sm,m,a)-log_m0(sp,m,a)+t*(am*am-ap*ap)/4).exp()
    ps,ms=sp+t*ap/2,sm+t*am/2
    dp=-acb(0,1)/2-acb(0,1)*t*app/4
    dm=acb(0,1)/2+acb(0,1)*t*amp/4
    dg=acb(0,1)*(am+ap)/2+acb(0,1)*t*(am*amp+ap*app)/4
    values=character_values(d,nmax)
    dz,dt=acb(0),acb(0)
    for n,chi in enumerate(values,start=1):
        if not chi:continue
        ln=arb(n).log()
        p=int(chi)*(t*ln*ln/4-ps*ln).exp()
        q=gamma*int(chi)*(t*ln*ln/4-ms*ln).exp()
        dz+=p*(-ln*dp)+q*(dg-ln*dm)
        dt+=p*ln*(ln-2*ap)/4+q*(ln*(ln-2*am)+am*am-ap*ap)/4
    return dz,dt

# Agreement with the preserved Arb box formula for actual retained M values.
for m,d in ((4,-4),(7,-7)):
    cfg_path=repo/'cases'/f'm{m:03d}_d{d:04d}.json'
    cfg=json.loads(cfg_path.read_text())
    os.environ['POLYMATH_CONFIG']=str(cfg_path)
    os.environ['POLYMATH_OUTPUT']=str(out/'unused_outputs')
    sys.modules.pop('04_certify_region_a',None)
    reference=importlib.import_module('04_certify_region_a')
    ctx.prec=256
    x,y,t=map(arb,(cfg['X'],cfg['y0'],cfg['t0']))
    for cap in ('1','3/4'):
        reference.D_CAP=arb(cap)
        for lo,hi in ((arb(0),t),(t/2,t),(t,t)):
            new=derivative_bounds_box(m,x,y,lo,hi,3989,cap)
            old=reference.derivative_bounds_rectangle(x,y,lo,hi,3989)
            record(f'box_reference_m{m}_D{cap}_lo{lo}_hi{hi}',
                   all(a.overlaps(b) for a,b in zip(new,old)),Dz=str(new[0]),Dt=str(new[1]))

# Independently differentiate by complex power series as well as product rules.
for m,d in ((3,-3),(4,-4),(5,5),(8,-8),(8,8)):
    for x_text in ('480','10000'):
        x=arb(x_text)
        for t_text in ('0','1/2'):
            t=arb(t_text);y=arb('1/3');nmax=8
            dz,dt=exact_finite_derivatives(m,d,x,y,t,nmax)
            z=acb(x,y)
            series_z=finite_function(acb_series([z,1],prec=2),acb(t),m,d,nmax)
            series_t=finite_function(z,acb_series([acb(t),1],prec=2),m,d,nmax)
            record(f'analytic_series_d{d}_x{x_text}_t{t_text}',
                   dz.overlaps(series_z[1]) and dt.overlaps(series_t[1]))
            bz,bt=derivative_bounds_box(m,x,y,t,t,nmax)
            record(f'derivative_majorant_d{d}_x{x_text}_t{t_text}',
                   bz>abs(dz) and bt>abs(dt),Dz=str(bz),actual_Dz=str(abs(dz)),
                   Dt=str(bt),actual_Dt=str(abs(dt)))

# Continuous local interval controls. The general proof is analytic, not a grid.
for m,d in ((4,-4),(7,-7)):
    cfg=json.loads((repo/'cases'/f'm{m:03d}_d{d:04d}.json').read_text())
    x,y,t=map(arb,(cfg['X'],cfg['y0'],cfg['t0']))
    dz,dt=exact_finite_derivatives(m,d,x,y,t,3989)
    bz,bt=derivative_bounds_box(m,x,y,t,t,3989)
    record(f'full_finite_derivative_majorants_m{m}',bz>abs(dz) and bt>abs(dt),
           Dz=str(bz),actual_Dz=str(abs(dz)),Dt=str(bt),actual_Dt=str(abs(dt)))
    series=finite_function(acb_series([acb(x,y),1],prec=2),acb(t),m,d,3989)
    record(f'full_finite_series_m{m}',dz.overlaps(series[1]))

for m,d in ((4,-4),(8,8)):
    x=arb('1000 +/- 1e-8');y=arb('0.3 +/- 1e-8');t=arb('0.2 +/- 1e-8')
    dz,dt=exact_finite_derivatives(m,d,x,y,t,8)
    bz,bt=derivative_bounds_box(m,1000-arb('1e-8'),arb('0.3')-arb('1e-8'),
                                 arb('0.2')-arb('1e-8'),arb('0.2')+arb('1e-8'),8)
    record(f'local_interval_derivatives_d{d}',bz>abs(dz) and bt>abs(dt))

# Saved replay cells: independently rebuild derivative and motion allowances.
for m,d in ((4,-4),(7,-7)):
    run=repo/'runs'/('m4_audit_20261017' if m==4 else 'm7_audit_20261017')
    folder=run if m==4 else run/'parent'
    candidates=list(folder.rglob('region_a_arb_certificate.csv'))
    if not candidates and m==7:candidates=list(run.rglob('region_a_arb_certificate.csv'))
    assert len(candidates)==1,candidates
    rows=list(csv.DictReader(candidates[0].open()))
    cfg=json.loads((repo/'cases'/('m004_d-004.json' if m==4 else 'm007_d-007_parent.json')).read_text())
    x,y,t0=map(arb,(cfg['X'],cfg['y0'],cfg['t0']))
    nseg=1207 if m==4 else 1383
    dzglobal,_=derivative_bounds_box(m,x,y,0,t0,3989)
    spatial=spatial_interpolation_bound(dzglobal,nseg)
    record(f'saved_global_spatial_m{m}',spatial.overlaps(arb(rows[0]['spatial_radius_upper'])))
    for j in sorted({0,len(rows)//2,len(rows)-2}):
        row=rows[j];lo=arb(row['t']);hi=arb(rows[j+1]['t'])
        dz,dt=derivative_bounds_box(m,x,y,lo,hi,3989)
        speed=boundary_speed(y,t0,hi,fixed_box=(m==7))
        path=dt+speed*dz
        record(f'saved_cell_derivatives_m{m}_j{j}',
               dt.overlaps(arb(row['Dt_function_upper'])) and path.overlaps(arb(row['Dt_path_upper'])),
               Dt=str(dt),path=str(path),speed=str(speed))
        rec_dt=arb(row['dt_upper'])
        record(f'saved_cell_duration_m{m}_j{j}',rec_dt.overlaps(hi-lo))

# Every reported passed configuration: rigorous integer separation on its
# enclosing box. This checks geometry only, not the historical margins.
cases=json.loads((repo/'audit/cases.json').read_text())
names=sorted({r['config_origin'] for r in cases if r['reported_passed'] and r.get('config_origin')})
geometry=[]
for name in names:
    cfg=json.loads((repo/'historical/workspace'/name).read_text())
    m=int(cfg['m']);x,y,t,cap=map(arb,(str(cfg['X']),str(cfg['y0']),str(cfg['t0']),str(cfg.get('D_cap','1'))))
    width=arb(1) if cfg.get('geometry_mode')=='fixed_box' else (cap*cap-y*y).sqrt()
    first,last=certified_truncation_range(m,x,width,t)
    record(f'saved_M_separation_{name}',first==last)
    geometry.append({'config':name,'M_min':first,'M_max':last})

# A real primitive-character conductor, used ONLY as a geometric test. X is
# chosen so a truncation boundary crosses the left edge at t=1/8.
m=200005;k=3890;t0=arb('1/4');y0=arb('1/10')
record('synthetic_fundamental_discriminant',m==5*13*17*181 and m%4==1)
x=4*arb.pi()*k*k/m-arb.pi()/32
width=(1-y0*y0).sqrt()
stripes=active_stripes(m,x,width,t0)
record('synthetic_variable_M_has_several_stripes',len(stripes)>=2)
ending=[r for r in stripes if r['M']==k-1][0]
record('synthetic_interior_stripe_endpoint',ending['t_end'].contains(arb('1/8')))
for tt in (arb(0),arb('1/16'),arb('1/8'),arb('3/16'),t0):
    # The lower integer boundary is ambiguous exactly at 1/8. Test a
    # positive rational distance to the right, with no float floor.
    for u in (arb('1/10'),arb('1/2'),arb('9/10')):
        xx=x+width*u
        n=(m*(xx+arb.pi()*tt/4)/(4*arb.pi())).sqrt().floor().unique_fmpz()
        assert n is not None
        stripe=[r for r in stripes if r['M']==int(n)][0]
        record('synthetic_branch_time_covered',bool(tt>=stripe['t_start']) and bool(tt<=stripe['t_end']))

# A genuinely positive stripe far shorter than the old missing-cell tolerance.
epsilon=arb('1e-50')
tiny_x=4*arb.pi()*k*k/m-arb.pi()*epsilon/4
tiny_stripes=active_stripes(m,tiny_x,width,t0)
tiny=[r for r in tiny_stripes if r['M']==k-1][0]
record('strict_interval_keeps_tiny_positive_stripe',tiny['t_end']>0 and tiny['t_end'].overlaps(epsilon))
record('old_missing_stripe_tolerance_is_not_a_general_proof',
       not (float(tiny['t_end'].mid())>float(tiny['t_start'].mid())+1e-40))

ambiguous=False
try:certified_truncation_range(4,arb('50000000 +/- 100000'),1,arb('1/4'))
except ArithmeticError:ambiguous=True
record('integer_separation_rejects_ambiguous_input',ambiguous)

for tt in (arb(0),arb('1/8'),arb('1/4')):
    speed=boundary_speed('1/10','1/4',tt)
    low=(arb('1/100')+2*(arb('1/4')-tt)).sqrt()
    high=(1-2*tt).sqrt()
    record('both_vertical_edges_covered',speed-arb.pi()/4>=1/high and (speed-arb.pi()/4).overlaps(1/low))
record('spatial_radius_half_segment',spatial_interpolation_bound(7,10).overlaps(arb('7/20')))
record('temporal_chain_rule_allowance',temporal_interpolation_bound(3,5,'1/10',2).overlaps(arb('11/10')))

# GP is a floating-point correspondence diagnostic, not the interval proof.
gp=Path(shutil.which('gp') or '/Applications/PariGP.app/Contents/Resources/bin/gp')
gp_status='not_run_GP_unavailable'
gp_version=None
if gp.exists():
    gp_version=subprocess.run([str(gp),'--version-short'],capture_output=True,text=True,check=True).stdout.strip()
    gp_dir=out/'gp_diagnostic';gp_dir.mkdir(exist_ok=True)
    source=(repo/'src/reference_snapshot/03_region_a.gp').read_text()
    source=re.sub(r'^CODE_OUTPUT_ROOT = .*?;$','CODE_OUTPUT_ROOT = '+json.dumps(str(gp_dir))+';',source,flags=re.M)
    for switch in ('RUN_LEFT_EDGE_CHECK','RUN_FULL_BOUNDARY_TIME_CHECK','RUN_ERROR_SCAN','RUN_RIEMANN_SIEGEL_COMPARISONS'):
        source=re.sub(r'^'+switch+r' = [01];$',switch+' = 0;',source,flags=re.M)
    (gp_dir/'selected_candidate.gp').write_text('m=4; d=-4; X=49999509.074627399444580; y0=13/100; t0=5031/20000; D_CAP=1; REGION_A_MOVING=1;\n')
    for m,d in ((4,-4),(7,-7)):
        cfg=json.loads((repo/'cases'/f'm{m:03d}_d{d:04d}.json').read_text())
        source+=f'\nprint("DERIV_GP_{m}=",derivative_bounds_rectangle({cfg["X"]},{cfg["y0"]},0,{cfg["t0"]},{m},3989));\n'
    program=gp_dir/'compare_derivatives.gp';program.write_text(source)
    p=subprocess.run([str(gp),'-q','-f'],input='\\r "'+str(program)+'"\nquit\n',capture_output=True,text=True,timeout=120)
    (gp_dir/'stdout.txt').write_text(p.stdout);(gp_dir/'stderr.txt').write_text(p.stderr)
    values=dict(re.findall(r'^(DERIV_GP_\d+)=\[([^\n]+)\]$',p.stdout,re.M))
    record('GP_diagnostic_execution',p.returncode==0 and len(values)==2)
    for m,d in ((4,-4),(7,-7)):
        cfg=json.loads((repo/'cases'/f'm{m:03d}_d{d:04d}.json').read_text())
        new=derivative_bounds_box(m,cfg['X'],cfg['y0'],0,cfg['t0'],3989)
        printed=[arb(v.replace(' ','').replace('E','e'))+arb('0 +/- 1e-65') for v in values[f'DERIV_GP_{m}'].split(',')]
        record(f'GP_box_correspondence_m{m}',len(printed)==2 and all(a.overlaps(b) for a,b in zip(new,printed)))
    gp_status='executed_float_diagnostics_only'

sources=['src/verification/derivatives.py','scripts/audit_derivatives.py',
         'src/reference_snapshot/03_region_a.gp','src/reference_snapshot/04_certify_region_a.py',
         'manuscript/Main_numerical_results.tex']
report={'status':'passed' if all(r['passed'] for r in checks) else 'failed',
        'scope':'Derivative formulas, interpolation rules, selected saved cells and integer truncation separation.',
        'precision_bits':ctx.prec,'full_zero_free_regions_rerun':False,
        'GP_status':gp_status,'GP_version':gp_version,
        'global_inequalities_proved_by_point_sampling':False,'historical_certificates_modified':False,
        'new_kernels_integrated_into_historical_verifiers':False,
        'checks':checks,'saved_configuration_geometry':geometry,
        'variable_M_test_is_a_zero_free_certificate':False,
        'synthetic_active_stripes':[{k:str(v) for k,v in r.items()} for r in stripes],
        'sources':[{'path':p,'sha256':digest(repo/p)} for p in sources]}
(out/'checks.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),
                  'failed':[r['check'] for r in checks if not r['passed']],
                  'configurations_checked':len(geometry)},indent=2))
raise SystemExit(0 if report['status']=='passed' else 1)
