#!/usr/bin/env python3
"""Check the exact domain inclusion and saved mesh coverage of the d=-7 replay.

This is a separate coverage audit, not an independent implementation of the
Riemann--Siegel error formulas or the interval function evaluator.
"""
from pathlib import Path
from fractions import Fraction as F
import csv
import hashlib
import json
from flint import arb, ctx

ctx.prec = 256
repo = Path(__file__).resolve().parents[1]
run = repo / 'runs/m7_audit_20261017'
out = repo / 'audit/m7'
out.mkdir(exist_ok=True)
issues = []

def check(condition, message):
    if not condition:
        issues.append(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def bounds(value):
    text = str(value).strip().strip('[]').strip()
    if '+/-' in text:
        center, radius = text.split('+/-')
        center, radius = F(center.strip() or '0'), F(radius.strip())
        return center-radius, center+radius
    value = F(text)
    return value, value

def rows(path):
    with path.open(newline='') as stream:
        return list(csv.DictReader(stream))

parent_dir = run / 'parent/arb_certification_m7_d-7'
child_dir = run / 'candidate/arb_certification_m7_d-7'
parent_path = parent_dir / 'certificate_m7_d-7.json'
child_path = child_dir / 'regions_bc_certificate_m7_d-7.json'
left_path = child_dir / 'left_edge_full_m7_d-7.json'
p = json.loads(parent_path.read_text())
b = json.loads(child_path.read_text())
l = json.loads(left_path.read_text())
pcfg = json.loads((run / 'parent/selected_candidate.json').read_text())
cfg = json.loads((run / 'candidate/selected_candidate.json').read_text())
X = F('28570747.258932396769524')
t = F(6743,25000)
y = F(3,20)
q = y*y+2*t
lam = t+y*y/2
check(q == F(28097,50000) and lam == F(28097,100000), 'incorrect exact candidate arithmetic')
for cert, expected in ((p,pcfg),(b,cfg),(l,cfg)):
    for key in ('m','d','X','t0','y0'):
        check(F(str(cert[key])) == F(str(expected[key])), 'certificate tuple mismatch: '+key)
    check(cert['status'] == 'passed', 'failed or incomplete interval report')
check(F(pcfg['t0']) == F(3,10) and F(pcfg['y0']) == F(1,10), 'parent box parameters')
check(p['region_a']['geometry_mode'] == 'fixed_box', 'parent geometry is not a fixed box')
check(F(pcfg['X']) == X == F(cfg['X']), 'different barrier abscissae')
check(t <= F(pcfg['t0']) and y >= F(pcfg['y0']), 'temporal or lower-height inclusion failed')
check(q < F(9,16), 'smaller strip not admissible')
check(F(2*10**8,7)-F(100)-F(4500,7) <= X <= F(2*10**8,7), 'outside Platt search window')
pi = arb.pi()
x = arb(str(X))
delta_min = (7*x/(4*pi)).sqrt()
delta_max = (7*(x+1+pi*arb('3/10')/4)/(4*pi)).sqrt()
check(bool(delta_min>3989) and bool(delta_max<3990), 'parent box does not have fixed M=3989')
time_rows = rows(parent_dir / 'region_a_arb_certificate.csv')
times = [F(row['t']) for row in time_rows]
check(len(times) == 233 and times[0] == 0 and times[-1] == F(3,10), 'parent mesh endpoints or node count')
check(all(v>u for u,v in zip(times,times[1:])), 'parent time mesh not ordered')
for j,row in enumerate(time_rows):
    check(int(row['j']) == j and int(row['M']) == 3989, 'parent time or M index '+str(j))
    for key, target in (('xleft',X),('xright',X+1)):
        lo,hi = bounds(row[key])
        check(lo <= target <= hi, 'parent '+key+' at node '+str(j))
    for key in ('endpoint_margin_lower','interval_margin_lower'):
        check(bounds(row[key])[0]>0, 'nonpositive '+key+' at node '+str(j))
    lo,hi = bounds(row['winding_interval'])
    check(-F(1,2)<lo<=hi<F(1,2), 'winding enclosure at node '+str(j))
    if j+1<len(times):
        lo,hi = bounds(row['dt_upper'])
        check(lo<=times[j+1]-times[j]<=hi, 'time step not enclosed at node '+str(j))
a = p['region_a']
check(a['all_polygon_windings_isolate_zero'] and a['all_endpoint_and_moving_time_margins_positive'], 'parent aggregate flags')
left = l['left_edge']
check(left['full_height_certified'] and F(left['y_lower_exact'])==y and F(left['y_upper_exact'])==1, 'candidate full left-edge interval')
lr = rows(child_dir / 'left_edge_full_arb_certificate.csv')
n = int(left['Nseg'])
check(len(lr)==n+1, 'full left-edge node count')
for j,row in enumerate(lr):
    intended = y+(1-y)*F(j,n)
    lo,hi = bounds(row['y'])
    check(lo<=intended<=hi, 'left-edge mesh ordinate '+str(j))
rb,rc = b['region_b'],b['region_c']
check(rb['left_edge_domain']=={'x':cfg['X'],'t':cfg['t0'],'y_min':cfg['y0'],'y_max':'1'}, 'b/c left-edge tuple')
check(b['Euler_prime_set']==[2,3,5,11,13,17], 'Euler prime set mismatch')
blocks = rows(child_dir / 'region_b_blocks_arb_m7_d-7.csv')
check(int(blocks[0]['Mlo'])==3989, 'finite blocks do not start at M(X,t0)')
check(int(blocks[-1]['Mhi'])==int(cfg['M1'])==185906, 'finite blocks do not reach tail cutoff')
check(int(rb['blocks_certified'])==len(blocks), 'block count mismatch')
for j,row in enumerate(blocks):
    check(int(row['Mhi'])>=int(row['Mlo']), 'empty M block '+str(j))
    if j:
        check(int(row['Mlo'])==int(blocks[j-1]['Mhi'])+1, 'gap between M blocks '+str(j))
    for key in ('top_clearance_lower','bottom_clearance_lower'):
        check(bounds(row[key])[0]>0, 'nonpositive '+key+' block '+str(j))
check(rc['monotonicity_condition_1'] and rc['monotonicity_condition_2'], 'tail monotonicity flags')
for key in ('left_edge_clearance_lower','right_edge_clearance_lower','minimum_top_edge_clearance_lower','minimum_bottom_edge_clearance_lower'):
    check(bounds(rb[key])[0]>0, 'nonpositive region-b '+key)
check(bounds(rc['claim_c_clearance_lower'])[0]>0, 'nonpositive region-c margin')
manifest = json.loads((run / 'producer_manifest.json').read_text())
for record in manifest['inputs']:
    check(sha(run / record['path'])==record['sha256'], 'changed frozen input '+record['path'])
widths = {}
for D in ('1','3/4'):
    cap = F(D)
    width2 = cap*cap-q
    check(0<=width2<=1, 'horizontal inclusion for D='+D)
    # For every 0<=s<=t: y<=Y(s)<=sqrt(q)<=D and U_D(s)<=D<=1.
    # The parent proves the entire [X,X+1] x [1/10,1] x [0,3/10].
    check(q<=cap*cap and cap<=1, 'vertical inclusion for D='+D)
    widths[D] = str(arb(str(width2)).sqrt())
report = {'scope':'d=-7 fresh source replay plus exact inclusion and saved-mesh coverage',
          'm':7,'d':-7,'X':str(X),'t0':str(t),'y0':str(y),'q':str(q),'lambda':str(lam),
          'caps':['1','3/4'],'required_horizontal_widths':widths,
          'parent_box':{'x':'[X,X+1]','y':'[1/10,1]','t':'[0,3/10]'},
          'delta_min':str(delta_min),'delta_max':str(delta_max),'M_fixed':3989,
          'region_a_nodes':len(time_rows),'full_left_edge_points':len(lr),
          'finite_M_blocks':len(blocks),'M1':185906,'regions_bc_precision_bits':b['precision_bits'],
          'issues':issues,'analytic_verifier_formulas_independently_implemented':False}
(out / 'coverage.json').write_text(json.dumps(report,indent=2)+'\n')
if not issues:
    composition = {'status':'passed_by_composition_of_fresh_replays','m':7,'d':-7,
                   'X':cfg['X'],'t0':str(t),'y0':str(y),'lambda':str(lam),'caps':['1','3/4'],
                   'region_a_parent':{'path':str(parent_path.relative_to(run)),'sha256':sha(parent_path)},
                   'candidate_left_edge':{'path':str(left_path.relative_to(run)),'sha256':sha(left_path)},
                   'regions_bc':{'path':str(child_path.relative_to(run)),'sha256':sha(child_path)},
                   'region_a_minimum_margin':a['minimum_moving_time_interval_margin_lower'],
                   'region_b_minimum_bottom_margin':rb['minimum_bottom_edge_clearance_lower'],
                   'region_c_margin':rc['claim_c_clearance_lower'],
                   'coverage_report':str((out/'coverage.json').relative_to(repo)),
                   'smaller_cap_requires_initial_strip_hypothesis':True,
                   'analytic_formula_audit_complete':False}
    (run / 'composed_certificate.json').write_text(json.dumps(composition,indent=2)+'\n')
print(json.dumps(report,indent=2))
raise SystemExit(1 if issues else 0)
