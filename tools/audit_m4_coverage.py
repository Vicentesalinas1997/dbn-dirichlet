#!/usr/bin/env python3
"""Case-specific exact geometry and saved-coverage audit for m=4.

This does not independently reimplement the analytic error estimates. It
checks saved mesh coverage, exact parameters, and the enclosing-domain logic.
A fresh verifier replay, when complete, is recorded separately.
"""
from pathlib import Path
from fractions import Fraction as F
import csv,hashlib,json,shutil
from flint import arb,ctx
ctx.prec=256
repo=Path(__file__).resolve().parents[1]
workspace=repo.parent
old=repo/'historical/workspace/codigosfinales2/output/m3_m4_stronger_pair_audit/m4_d-4'
run=repo/'runs/m4_audit_20261017'
out=repo/'audit/m4';out.mkdir(exist_ok=True)
issues=[]
def check(flag,what):
 if not flag:issues.append(what)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def interval(text):
 s=str(text).strip().strip('[]').strip()
 if '+/-' in s:
  c,r=s.split('+/-');v=F(c.strip()) if c.strip() else F(0);e=F(r.strip());return v-e,v+e
 v=F(s);return v,v
cfg=json.loads((old/'selected_candidate.json').read_text())
t=F(cfg['t0']);y=F(cfg['y0']);X=F(cfg['X']);q=y*y+2*t
check(q==F(13,25),'incorrect q');check(t+y*y/2==F(13,50),'incorrect lambda')
check(F(2*10**8,4)-1225<=X<=F(2*10**8,4),'outside Platt window')
pi=arb.pi();x=arb(cfg['X']);ta=arb(cfg['t0']);ya=arb(cfg['y0'])
wide=(1-ya*ya).sqrt();required=(1-ya*ya-2*ta).sqrt()
check(bool(wide>required),'enclosing horizontal width does not cover required width')
delta0=(x/pi).sqrt();delta1=((x+wide+pi*ta/4)/pi).sqrt()
check(bool(delta0>3989) and bool(delta1<3990),'M=3989 is not globally certified')
rows=list(csv.DictReader((old/'arb_certification_m4_d-4/region_a_arb_certificate.csv').open()))
times=[F(r['t']) for r in rows]
check(len(rows)==382,'unexpected boundary node count')
check(times[0]==0 and times[-1]==t,'time mesh endpoints')
check(all(b>a for a,b in zip(times,times[1:])),'time mesh ordering')
check([int(r['j']) for r in rows]==list(range(len(rows))),'nonconsecutive node indices')
for j,r in enumerate(rows):
 check(int(r['M'])==3989,f'M at node {j}')
 lo,hi=interval(r['xleft']);check(lo<=X<=hi,f'left abscissa at node {j}')
 # The verifier's own point reconstruction is replayed separately. Here we
 # check all saved right edges against the enclosing abscissa with Arb.
 check(bool(abs(arb(r['xright'])-(x+wide))<arb('1e-40')),f'right abscissa at node {j}')
 for col in ('endpoint_margin_lower','interval_margin_lower'):
  check(interval(r[col])[0]>0,f'{col} at node {j}')
 lo,hi=interval(r['winding_interval']);check(-F(1,2)<lo<=hi<F(1,2),f'winding at node {j}')
 if j+1<len(rows):
  lo,hi=interval(r['dt_upper']);check(lo<=times[j+1]-times[j]<=hi,f'time step at node {j}')
# Every vertical side of the moving rectangles has speed at most 1/y0;
# both heights lie between y0 and D, and the required barrier is narrower.
check(q<F(9,16)<1,'D=3/4 admissibility')
oldcert=json.loads((old/'arb_certification_m4_d-4/certificate_m4_d-4_all.json').read_text())
left=oldcert['left_edge'];bc=oldcert['region_b_c'];b=bc['region_b'];c=bc['region_c']
check(left['full_height_certified'] and F(left['y_lower_exact'])==y and F(left['y_upper_exact'])==1,'full left-edge domain')
leftcsv=list(csv.DictReader((old/'arb_certification_m4_d-4/left_edge_full_arb_certificate.csv').open()))
# The bound uses a uniform mesh; recorded y values are balls at exact intended
# ordinates. Check that each intended ordinate is enclosed.
for j,r in enumerate(leftcsv):
 target=y+(1-y)*F(j,4000)
 lo,hi=interval(r['y'])
 check(lo<=target<=hi,f'left-edge ordinate {j}')
check(len(leftcsv)==4001,'left-edge point count')
blocks=list(csv.DictReader((old/'arb_certification_m4_d-4/region_b_blocks_arb_m4_d-4.csv').open()))
check(int(blocks[0]['Mlo'])==3989,'first finite M block')
check(int(blocks[-1]['Mhi'])==int(c['M1']),'last finite M block')
for j,r in enumerate(blocks):
 check(int(r['Mhi'])>=int(r['Mlo']),f'empty finite block {j}')
 if j:check(int(r['Mlo'])==int(blocks[j-1]['Mhi'])+1,f'finite M gap {j}')
 for col in ('top_clearance_lower','bottom_clearance_lower'):check(interval(r[col])[0]>0,f'{col} block {j}')
check(c['monotonicity_condition_1'] and c['monotonicity_condition_2'],'saved tail monotonicity flags')
check(int(c['M1'])==int(cfg['M1'])==530969,'tail cutoff mismatch')
gamma=arb('0.577215664901533')
check(bool(gamma>arb.const_euler()),'Euler constant upper bound')
B=(pi/16).exp()*2*(arb(2)/(8*arb(2).sqrt())+(1+(8*pi).log()/2+gamma/2+arb(2).log())/pi+arb(2).sqrt()*(-8*pi).exp()/(4*pi*pi))
# Preserve a few additional historical files not reached by explicit JSON
# links in checkpoint 1. They add context but do not prove producer identity.
original=workspace/'codigosfinales2/output/m3_m4_stronger_pair_audit'
context=[]
for rel in ('summary.json','m4_d-4/region_a.gp','m4_d-4/region_a_arb.log','m4_d-4/regions_bc_arb.log','m4_d-4/region_a_gp.log','m4_d-4/export.log'):
 p=original/rel;dest=out/'historical_context'/rel;dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists():
  if p.is_file():check(digest(dest)==digest(p),'historical context copy changed: '+rel)
 elif p.is_file():shutil.copyfile(p,dest)
 else:
  issues.append('missing historical context: '+rel);continue
 context.append({'file':str(dest.relative_to(repo)),'sha256':digest(dest)})
replay=json.loads((run/'replay_state.json').read_text()) if (run/'replay_state.json').exists() else {'status':'not started'}
if replay['status']=='passed_saved_code_replay':
 manifest=json.loads((run/'producer_manifest.json').read_text())
 for r in manifest['inputs']:check(digest(run/r['path'])==r['sha256'],'replay input changed: '+r['path'])
 fresh=json.loads((run/replay['certificate']).read_text())
 check(fresh['status']=='passed','fresh certificate status')
 for k in ('m','d','t0','y0','X'):check(F(str(fresh[k]))==F(cfg[k]),'fresh parameter mismatch: '+k)
result={'scope':'m=4 exact geometry, saved coverage and documented source replay',
 'parameters':{'m':4,'d':-4,'X':cfg['X'],'t0':str(t),'y0':str(y),'lambda':'13/50','q':str(q)},
 'required_width_D1':str(required),'certified_enclosing_width_D1':str(wide),
 'required_width_D34':str((arb(9)/16-ya*ya-2*ta).sqrt()),
 'delta_min':str(delta0),'delta_max':str(delta1),'M_fixed':3989,
 'region_a_nodes':len(rows),'region_a_intervals':len(rows)-1,'spatial_segments_per_side':1207,
 'full_left_edge_points':len(leftcsv),'finite_M_blocks':len(blocks),'M1':530969,
 'region_a_C0_majorant':'logarithmic upper bound eq:C0_uniform_log',
 'region_a_C0_value':str(B),'regions_bc_C0_majorant':'3.33*sqrt(m)=6.66',
 'historical_producer_identity':'not reconstructed; no contemporaneous source hashes found',
 'fresh_replay_status':replay['status'],'historical_context':context,'issues':issues,
 'analytic_verifier_formulas_independently_implemented':False,
 'cross_character_certification_claimed':False}
if replay['status']=='passed_saved_code_replay':
 fresh_bc=json.loads((run/'arb_certification_m4_d-4/regions_bc_certificate_m4_d-4.json').read_text())
 result['fresh_regions_bc_precision_bits']=fresh_bc['precision_bits']
 result['historical_regions_bc_precision_bits_reported_in_log']=128
 result['precision_note']='Verifier a import resets shared Arb precision to 256 after verifier bc initially sets 128; the fresh run records actual 256.'
(out/'coverage.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='historical_context'},indent=2))
raise SystemExit(1 if issues else 0)
