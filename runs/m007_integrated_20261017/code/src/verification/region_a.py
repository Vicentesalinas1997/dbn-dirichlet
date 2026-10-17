"""Maintained region-(a) and full-left-edge interval verification.

GP supplies only subdivision counts and interior time nodes. Geometry,
finite sums, winding intervals, derivatives and error bounds are recomputed.
The claims remain conditional on the manuscript's analytic error estimates.
"""
import csv
import json
from collections import defaultdict
from flint import arb, ctx
from .ab_errors import ab_uniform,ab_stripe
from .c_errors import c_uniform,c_time_cell
from .derivatives import (derivative_bounds_box,spatial_interpolation_bound,
                          temporal_interpolation_bound,boundary_speed)
from .geometry import BarrierGeometry,polygon_points,require_stripe_coverage
from .taylor import TaylorEvaluator,add_complex_error,ETA_NUM,E_TERMS


def minimum(values):
    values = iter(values)
    result = next(values)
    for value in values: result = result.min(value)
    return result


def maximum(values):
    values = iter(values)
    result = next(values)
    for value in values: result = result.max(value)
    return result


def read_rows(path):
    with path.open(newline='') as stream:
        return list(csv.DictReader(stream))


def polygon_certificate(evaluator,t,key,points,error):
    values = [add_complex_error(evaluator.evaluate(x,y,t,key),error) for x,y in points]
    lower = minimum(v.abs_lower() for v in values)
    if not lower>0:
        raise ArithmeticError('A mesh value contains zero.')
    increments = [(values[(j+1)%len(values)]/value).arg() for j,value in enumerate(values)]
    if not all(inc.abs_upper()<arb.pi()/2 for inc in increments):
        raise ArithmeticError('A polygon argument increment is not separated inside (-pi/2,pi/2).')
    turns = sum(increments,arb(0))/(2*arb.pi())
    if not (turns>arb('-1/2') and turns<arb('1/2')):
        raise ArithmeticError('The winding interval does not isolate zero.')
    return lower,turns,maximum(inc.abs_upper() for inc in increments)


class RegionAVerifier:
    def __init__(self,config,output):
        self.geometry = BarrierGeometry(config)
        self.config,self.output = config,output
        self.tag = f"m{self.geometry.m}_d{self.geometry.d}"
        self.cert_dir = output/f'arb_certification_{self.tag}'
        self.cert_dir.mkdir(parents=True,exist_ok=True)
        self.evaluators = {}

    def evaluator(self,nmax):
        if nmax not in self.evaluators:
            g = self.geometry
            evaluator = TaylorEvaluator(g.m,g.d,g.x,nmax)
            error,hypotheses = evaluator.remainder(g.t0)
            diagnostic = evaluator.direct_comparison(g.t0,g.y0,g.cap,error)
            self.evaluators[nmax] = evaluator,error,hypotheses,diagnostic
        return self.evaluators[nmax]

    def boundary(self,mesh_dir):
        g = self.geometry
        summaries = read_rows(mesh_dir/f'summary_boundary_time_{self.tag}.csv')
        details = read_rows(mesh_dir/f'boundary_time_{self.tag}.csv')
        by_m = defaultdict(list)
        for row in details: by_m[int(row['M'])].append(row)
        if len({int(row['M']) for row in summaries})!=len(summaries):
            raise ValueError('Duplicate stripe summaries are not accepted.')
        stripes = g.stripes()
        require_stripe_coverage(stripes,by_m)
        require_stripe_coverage(stripes,[int(row['M']) for row in summaries])
        output = self.cert_dir/'region_a_arb_certificate.csv'
        margins,endpoints,winds,angles,cells = [],[],[],[],[]
        count = 0
        with output.open('x',newline='') as stream:
            writer = csv.writer(stream)
            writer.writerow(['M','j','t','time_anchor','xleft','xright','arb_min_modulus_lower',
                'winding_interval','max_arg_increment_upper','spatial_radius_upper','eAB_upper',
                'eC_upper','Dz_local_upper','Dt_function_upper','speed_upper','dt_upper',
                'endpoint_margin_lower','interval_margin_lower'])
            for stripe in stripes:
                nmax = stripe['M']
                rows = sorted(by_m[nmax],key=lambda row:int(row['j']))
                summary = next(row for row in summaries if int(row['M'])==nmax)
                nseg = int(summary['Nseg'])
                if nseg<1 or len(rows)!=int(summary['number_of_time_intervals'])+1:
                    raise ValueError('Invalid subdivision count.')
                nodes = g.mesh(stripe,rows)
                evaluator,error,hypotheses,diagnostic = self.evaluator(nmax)
                lo,hi = nodes[0].value.lower(),nodes[-1].value.upper()
                dz,_ = derivative_bounds_box(g.m,g.x,g.y0,lo,hi,nmax,g.cap)
                spatial = spatial_interpolation_bound(dz,nseg)
                eab = ab_stripe(g.m,g.x,g.y0,lo,hi,nmax,g.cap)
                local_margins,local_endpoints = [],[]
                for j,node in enumerate(nodes):
                    rectangle = g.rectangle(nmax,node)
                    minmod,winding,angle = polygon_certificate(evaluator,node.value,
                        ('boundary',nmax,j),polygon_points(rectangle,nseg),error)
                    ec = c_uniform(g.m,g.x,rectangle[2],node.value,g.cap)
                    endpoint = minmod-spatial-arb(ETA_NUM)-eab-ec
                    dz_local,dt_function,speed,duration = (arb(0),)*4
                    margin = endpoint
                    if j+1<len(nodes):
                        right = nodes[j+1].value.upper()
                        left = node.value.lower()
                        duration = (nodes[j+1].value-node.value).upper()
                        dz_local,dt_function = derivative_bounds_box(
                            g.m,g.x,g.y0,left,right,nmax,g.cap)
                        speed = boundary_speed(g.y0,g.t0,right,g.cap,g.fixed)
                        ymin = g.y0 if g.fixed else (g.y0**2+2*(g.t0-right)).sqrt().lower()
                        ec = c_time_cell(g.m,g.x,ymin,left,right,g.cap)
                        transport = temporal_interpolation_bound(dz_local,dt_function,duration,speed)
                        margin = minmod-spatial-arb(ETA_NUM)-eab-ec-transport
                        local_margins.append(margin)
                    if not (endpoint>0 and margin>0):
                        raise ArithmeticError(f'Nonpositive boundary margin: M={nmax}, j={j}.')
                    local_endpoints.append(endpoint)
                    winds.append(winding.abs_upper())
                    angles.append(angle)
                    writer.writerow([nmax,j,node.exact or str(node.value),node.anchor,
                        str(rectangle[0]),str(rectangle[1]),str(minmod),str(winding),str(angle),
                        str(spatial),str(eab),str(ec),str(dz_local),str(dt_function),str(speed),
                        str(duration),str(endpoint),str(margin)])
                    if j%50==0:
                        print(f'M={nmax}; node {j}/{len(nodes)-1}; interval margin={margin}',flush=True)
                count += len(nodes)
                margins.extend(local_margins)
                endpoints.extend(local_endpoints)
                cells.append({'M':nmax,'active_time_start':str(nodes[0].value),
                    'active_time_end':str(nodes[-1].value),'nodes':len(nodes),'Nseg':nseg,
                    'E50_remainder_upper':str(error),'E50_hypotheses':hypotheses,
                    'direct_finite_sum_cross_check_diagnostic':diagnostic,
                    'Dz_global_upper':str(dz),'eAB_upper':str(eab),
                    'minimum_endpoint_margin_lower':str(minimum(local_endpoints)),
                    'minimum_moving_time_interval_margin_lower':str(minimum(local_margins))})
        return {'geometry_mode':'fixed_box' if g.fixed else 'moving_strip',
            'width_upper':str(g.width),'width_formula':'1' if g.fixed else 'sqrt(D_cap^2-y0^2)',
            'active_M_stripes':[s['M'] for s in stripes],'number_of_active_M_stripes':len(stripes),
            'total_time_nodes':count,'cells':cells,
            'minimum_endpoint_margin_lower':str(minimum(endpoints)),
            'minimum_moving_time_interval_margin_lower':str(minimum(margins)),
            'maximum_winding_interval_abs_upper':str(maximum(winds)),
            'maximum_argument_increment_upper':str(maximum(angles)),
            'all_polygon_windings_isolate_zero':True,
            'all_endpoint_and_moving_time_margins_positive':True,
            'all_positive_width_stripes_enumerated_with_Arb':True,
            'time_endpoints_reconstructed_from_stripe_formulas':True,
            'GP_function_values_and_bounds_used':False,'csv_certificate':str(output)}

    def left_edge(self,nseg):
        g = self.geometry
        delta = (g.m*(g.x+arb.pi()*g.t0/4)/(4*arb.pi())).sqrt()
        integer = delta.floor().unique_fmpz()
        if integer is None:
            raise ArithmeticError('The left-edge truncation is not separated from an integer.')
        nmax = int(integer)
        evaluator,error,hypotheses,diagnostic = self.evaluator(nmax)
        dz,_ = derivative_bounds_box(g.m,g.x,g.y0,g.t0,g.t0,nmax,g.cap)
        radius = spatial_interpolation_bound(dz,nseg,g.cap-g.y0)
        moduli,phases = [],[]
        output = self.cert_dir/'left_edge_full_arb_certificate.csv'
        with output.open('x',newline='') as stream:
            writer = csv.writer(stream)
            writer.writerow(['j','y','arb_abs_lower_at_mesh','interpolated_abs_lower','arg_lower','arg_upper'])
            for j in range(nseg+1):
                y = g.y0+(g.cap-g.y0)*arb(j)/nseg
                value = add_complex_error(evaluator.evaluate(g.x,y,g.t0,'left-final-time'),error)
                enlarged = add_complex_error(value,radius)
                lower,phase = enlarged.abs_lower(),enlarged.arg()
                if not (lower>0 and phase.abs_upper()<arb.pi()/2):
                    raise ArithmeticError('Left-edge interpolation or principal phase failed.')
                moduli.append(lower)
                phases.append(phase.abs_upper())
                writer.writerow([j,str(y),str(value.abs_lower()),str(lower),str(phase.lower()),str(phase.upper())])
        la,psi = minimum(moduli),maximum(phases)
        eab,ec = ab_uniform(g.m,g.x,g.y0,g.t0,g.cap),c_uniform(g.m,g.x,g.y0,g.t0,g.cap)
        return {'domain':'full left edge for region (b)','y_lower_exact':str(self.config['y0']),
            'y_upper_exact':str(self.config.get('D_cap','1')),'full_height_certified':True,
            'M':nmax,'Nseg':nseg,'points':nseg+1,'independent_Arb_Dz_edge_upper':str(dz),
            'Taylor_remainder_upper':str(error),'E50_hypotheses':hypotheses,
            'direct_finite_sum_cross_check_diagnostic':diagnostic,'interpolation_radius_upper':str(radius+error),
            'L_a_lower_bound':str(la),'psi_a_upper_bound_radians':str(psi),'eAB_uniform_upper':str(eab),
            'eC_uniform_upper':str(ec),'left_edge_minimum_margin_lower':str(la-eab-ec),
            'csv_certificate':str(output)}

    def report(self,mesh_dir=None,left_segments=None):
        g = self.geometry
        report = {'status':'in progress','m':g.m,'d':g.d,
            **{k:str(self.config[k]) for k in ('X','t0','y0')},
            'D_cap':str(self.config.get('D_cap','1')),'precision_bits':ctx.prec,
            'arithmetic':'Arb/Acb ball arithmetic','Taylor_terms':E_TERMS,'eta_num':ETA_NUM,
            'scope':'Numerical region checks conditional on the manuscript analytic estimates; no GRH verification is performed.'}
        target = self.cert_dir/(f'certificate_{self.tag}.json' if mesh_dir else f'left_edge_full_{self.tag}.json')
        if target.exists():
            raise FileExistsError('An existing certificate is never overwritten.')
        target.write_text(json.dumps(report,indent=2)+'\n')
        try:
            if mesh_dir: report['region_a'] = self.boundary(mesh_dir)
            if left_segments:
                report['left_edge'] = self.left_edge(left_segments)
                left = {k:v for k,v in report.items() if k!='region_a'}
                left['status'] = 'passed'
                separate = self.cert_dir/f'left_edge_full_{self.tag}.json'
                if separate!=target:
                    with separate.open('x') as stream: json.dump(left,stream,indent=2);stream.write('\n')
            report['status'] = 'passed'
        except Exception as error:
            report.update(status='failed',failure_type=type(error).__name__,failure=str(error))
            raise
        finally:
            target.write_text(json.dumps(report,indent=2)+'\n')
        return target
