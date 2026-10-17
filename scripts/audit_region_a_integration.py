#!/usr/bin/env python3
"""Exercise coverage, endpoint anchors, and winding rejection in the maintained verifier."""
from pathlib import Path
import argparse
import json
import sys
from flint import acb,arb,ctx

repo = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(repo))
from src.verification.geometry import BarrierGeometry,polygon_points,require_stripe_coverage
from src.verification.derivatives import certified_truncation_range
from src.verification.region_a import polygon_certificate,read_rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args()
    ctx.prec = 256
    checks = []
    def check(name,condition):
        checks.append({'check':name,'passed':bool(condition)})
        if not condition: raise AssertionError(name)
    def rejects(name,operation,exception=ValueError):
        try: operation()
        except exception: check(name,True)
        else: check(name,False)
    for m,folder in ((4,'m4_audit_20261017'),(7,'m7_audit_20261017/parent')):
        root = repo/'runs'/folder
        cfg = json.loads((root/'selected_candidate.json').read_text())
        g = BarrierGeometry(cfg)
        stripes = g.stripes()
        check(f'm{m}_constant_M',len(stripes)==1 and stripes[0]['M']==3989)
        rows = read_rows(root/f'gp_region_a_full_boundary_time/boundary_time_m{m}_d{-m}.csv')
        nodes = g.mesh(stripes[0],rows)
        check(f'm{m}_start_exact_zero',nodes[0].value.is_zero())
        check(f'm{m}_end_contains_t0',nodes[-1].value.overlaps(g.t0))
        for node in (nodes[0],nodes[len(nodes)//2],nodes[-1]):
            rectangle = g.rectangle(3989,node)
            check(f'm{m}_{node.anchor}_positive_rectangle',rectangle[1]>rectangle[0] and rectangle[3]>rectangle[2])
        damaged = [dict(row) for row in rows]
        damaged[0]['t'],damaged[-1]['t'] = '999','-999'
        rebuilt = g.mesh(stripes[0],damaged)
        check(f'm{m}_printed_endpoints_not_trusted',rebuilt[0].value.is_zero() and rebuilt[-1].value.overlaps(g.t0))
        damaged[1]['t'] = '-1'
        rejects(f'm{m}_invalid_interior_time_rejected',lambda:g.mesh(stripes[0],damaged))
    g = BarrierGeometry({'m':200005,'d':200005,'X':'1000','y0':'1/10','t0':'1/4','D_cap':'1'})
    k = 3890
    g.x = 4*arb.pi()*k*k/g.m-arb.pi()/32
    stripes = g.stripes()
    check('variable_M_several_stripes',len(stripes)>1)
    require_stripe_coverage(stripes,[s['M'] for s in stripes])
    for omitted in stripes:
        rejects('missing_variable_M_stripe_rejected_'+str(omitted['M']),
                lambda:require_stripe_coverage(stripes,[s['M'] for s in stripes if s!=omitted]))
    collapsed = 0
    for stripe in stripes:
        nodes = g.mesh(stripe,[{'j':'0','t':'0'},{'j':'1','t':'1'}])
        for node in nodes:
            rectangle = g.rectangle(stripe['M'],node)
            if (node.anchor=='start' and stripe['t_start']>0) or (node.anchor=='end' and stripe['t_end']<g.t0):
                # Identity, not a small difference: both coordinates are the same object.
                check('collapsed_endpoint_identity_'+str(stripe['M'])+node.anchor,rectangle[0] is rectangle[1])
                collapsed += 1
    check('variable_M_exercised_collapsed_endpoints',collapsed>0)
    epsilon = arb('1e-50')
    g.x = 4*arb.pi()*k*k/g.m-arb.pi()*epsilon/4
    tiny = [s for s in g.stripes() if s['M']==k-1][0]
    check('positive_1e_minus_50_stripe_retained',tiny['t_end']>0 and tiny['t_end'].overlaps(epsilon))
    rejects('tiny_missing_stripe_rejected',lambda:require_stripe_coverage(g.stripes(),[s['M'] for s in g.stripes() if s['M']!=k-1]))
    rejects('unresolved_integer_tie_is_inconclusive',
            lambda:certified_truncation_range(4,arb.pi()*10000,1,'1/4'),ArithmeticError)
    class Constant:
        def evaluate(self,x,y,t,key): return acb(2)
    class OneZero:
        def evaluate(self,x,y,t,key): return acb(x,y)
    regular = polygon_points((arb(-1),arb(1),arb(-1),arb(1)),16)
    collapsed = polygon_points((arb(1),arb(1),arb(-1),arb(1)),16)
    for name,points in (('rectangle',regular),('degenerate_rectangle',collapsed)):
        lower,winding,_ = polygon_certificate(Constant(),arb(0),name,points,arb('1e-12'))
        check(name+'_constant_nonzero_winding',lower>1 and winding.contains(arb(0)))
    rejects('one_interior_zero_is_rejected',lambda:polygon_certificate(OneZero(),arb(0),'zero',regular,arb('1e-12')),ArithmeticError)
    report = {'status':'passed','precision_bits':ctx.prec,'checks':checks,
              'synthetic_geometry_is_an_L_zero_free_certificate':False,
              'real_L_regions_rerun_by_this_test':False}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('x') as stream:json.dump(report,stream,indent=2);stream.write('\n')
    print('Integration checks passed:',len(checks))

if __name__=='__main__':main()
