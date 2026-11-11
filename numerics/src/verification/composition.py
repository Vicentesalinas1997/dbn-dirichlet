"""Compose fresh numerical records after checking exact tuples and domain inclusion."""
import csv
import hashlib
import json
from fractions import Fraction as F
from flint import arb


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compose(run,parent_folder,candidate_folder, *, write=True):
    parent,candidate = run/parent_folder,run/candidate_folder
    pcfg = json.loads((parent/'selected_candidate.json').read_text())
    cfg = json.loads((candidate/'selected_candidate.json').read_text())
    tag = f"m{int(cfg['m'])}_d{int(cfg['d'])}"
    apath = parent/f'arb_certification_{tag}/certificate_{tag}.json'
    lpath = candidate/f'arb_certification_{tag}/left_edge_full_{tag}.json'
    bpath = candidate/f'arb_certification_{tag}/regions_bc_certificate_{tag}.json'
    a,l,b = [json.loads(path.read_text()) for path in (apath,lpath,bpath)]
    def require(condition,message):
        if not condition: raise ArithmeticError(message)
    def positive(text): return bool(arb(text)>0)
    def exact_tuple(report,config):
        require(report['status']=='passed','A component report did not pass.')
        for key in ('m','d','X','t0','y0'):
            require(F(str(report[key]))==F(str(config[key])),'Mismatched component parameter: '+key)
    exact_tuple(a,pcfg)
    exact_tuple(l,cfg)
    exact_tuple(b,cfg)
    for key in ('m','d','X'):
        require(F(str(cfg[key]))==F(str(pcfg[key])),'Parent and candidate differ: '+key)
    ra,le,rb,rc = a['region_a'],l['left_edge'],b['region_b'],b['region_c']
    require(ra['all_polygon_windings_isolate_zero'] and ra['all_endpoint_and_moving_time_margins_positive'],
            'Parent region-(a) flags failed.')
    require(ra['all_positive_width_stripes_enumerated_with_Arb'], 'Uncertified stripe enumeration.')
    require(positive(ra['minimum_moving_time_interval_margin_lower']), 'Nonpositive region-(a) margin.')
    cap = F(str(cfg.get('D_cap','1')))
    require(le['full_height_certified'] and F(le['y_lower_exact'])==F(cfg['y0'])
            and F(le['y_upper_exact'])==cap,'The full left edge is not covered.')
    require(rb['left_edge_domain']=={'x':str(cfg['X']),'t':str(cfg['t0']),
                'y_min':str(cfg['y0']),'y_max':str(cfg.get('D_cap','1'))},'Region-(b) domain differs.')
    require(arb(rb['L_a_lower_bound']).overlaps(arb(le['L_a_lower_bound']))
            and arb(rb['psi_a_upper_bound_radians']).overlaps(arb(le['psi_a_upper_bound_radians'])),
            'Region (b) did not consume the new left-edge bounds.')
    block_path = candidate/f'arb_certification_{tag}/region_b_blocks_arb_{tag}.csv'
    with block_path.open(newline='') as stream: blocks = list(csv.DictReader(stream))
    require(bool(blocks) and len(blocks)==rb['blocks_certified'],'Finite block count differs.')
    require(int(blocks[0]['Mlo'])==le['M'],'Finite blocks do not start at the verified left-edge M.')
    require(int(blocks[-1]['Mhi'])==int(cfg['M1'])==int(rc['M1']),'Finite blocks and tail cutoff differ.')
    for j,row in enumerate(blocks):
        require(int(row['Mhi'])>=int(row['Mlo']),'Empty finite M block.')
        if j: require(int(row['Mlo'])==int(blocks[j-1]['Mhi'])+1,'Gap in finite M blocks.')
        require(positive(row['top_clearance_lower']) and positive(row['bottom_clearance_lower']),
                'Nonpositive finite-block clearance.')
    for key in ('left_edge_clearance_lower','right_edge_clearance_lower',
                'minimum_top_edge_clearance_lower','minimum_bottom_edge_clearance_lower'):
        require(positive(rb[key]),'Nonpositive region-(b) clearance: '+key)
    require(rc['monotonicity_condition_1'] and rc['monotonicity_condition_2']
            and positive(rc['claim_c_clearance_lower']),'Tail certificate failed.')
    require(b['Euler_prime_set']==[int(p) for p in cfg['Euler_primes']],'Euler prime set differs.')
    for record in json.loads((run/'producer_manifest.json').read_text())['inputs']:
        require(digest(run/record['path'])==record['sha256'],'Changed frozen producer input: '+record['path'])
    t,y = F(cfg['t0']),F(cfg['y0'])
    pt,py,pcap = F(pcfg['t0']),F(pcfg['y0']),F(str(pcfg.get('D_cap','1')))
    q = y*y+2*t
    caps = []
    for dtext in ('1','3/4'):
        dcap = F(dtext)
        if not (q<dcap*dcap and dcap<=cap): continue
        if ra['geometry_mode']=='fixed_box':
            require(t<=pt and y>=py and dcap<=pcap,'The parent fixed box does not cover the candidate.')
            require(dcap*dcap-q<=1,'The required barrier is wider than its parent box.')
        else:
            require(t==pt and y==py and dcap<=pcap,'Unsupported moving-strip reuse.')
            require(dcap*dcap-q<=pcap*pcap-py*py,'Moving parent width does not cover the required barrier.')
        caps.append(dtext)
    require(bool(caps),'No admissible strip cap was covered.')
    components = {name:{'path':str(path.relative_to(run)),'sha256':digest(path)}
                  for name,path in (('region_a',apath),('full_left_edge',lpath),('regions_bc',bpath))}
    report = {'status':'passed_numerical_regions','m':int(cfg['m']),'d':int(cfg['d']),
        'X':str(cfg['X']),'t0':str(t),'y0':str(y),'lambda_pair':str(t+y*y/2),'q':str(q),
        'caps':caps,'components':components,'region_a_parent_geometry':ra['geometry_mode'],
        'region_a_minimum_margin':ra['minimum_moving_time_interval_margin_lower'],
        'region_b_minimum_bottom_margin':rb['minimum_bottom_edge_clearance_lower'],
        'region_c_margin':rc['claim_c_clearance_lower'],'finite_M_blocks':len(blocks),
        'region_a_precision_bits':a['precision_bits'],'regions_bc_precision_bits':b['precision_bits'],
        'regions_bc_implementation':'preserved source; its numerical regions were recomputed',
        'smaller_cap_requires_initial_global_strip_hypothesis':True,
        'upstream_analytic_formula_audit_complete':False,
        'scope':'Fresh interval numerical checks and exact domain inclusion. This report does not establish the initial global strip hypothesis or the manuscript analytic remainder theorems.'}
    if not write:
        return report
    path = run/'combined_certificate.json'
    with path.open('x') as stream:json.dump(report,stream,indent=2);stream.write('\n')
    return path
