#!/usr/bin/env python3
"""Control-point checks for the analytic Stirling and Dirichlet-term audit.

The continuous-domain arguments are recorded separately in the audit note.
These checks neither run a zero-free certificate nor prove uniformity by sampling.
"""
from pathlib import Path
import argparse
import hashlib
import json
from fractions import Fraction as F
from flint import acb,arb,ctx

repo = Path(__file__).resolve().parents[1]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def stirling_remainder(z):
    return z.lgamma()-(z-arb('1/2'))*z.log()+z-(2*arb.pi()).log()/2

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args()
    ctx.prec = 256
    checks = []
    def record(name,condition,**data):
        checks.append({'check':name,'passed':bool(condition),**data})
        if not condition:
            raise ArithmeticError('Failed audit control: '+name)

    coefficient = (1+arb.pi()**2/6)*(1+2*arb(2).sqrt())/(16*arb.pi()**3)
    record('right_half_plane_remainder_coefficient',coefficient<arb('0.0205'),upper=str(coefficient))
    record('geometric_series_offset',12*F('0.0205')==F('0.246'))
    # The last equality is between exact rational expressions, not rounded decimals.
    record('logarithm_conversion_offset',F('0.246')+F(1,12)<F('0.33'))
    record('reflection_margin_constants',F(1,114)<F('0.17')/12)
    record('reflection_exponential_endpoint',arb(6).exp()>115 and 2*arb.pi()>6)

    for real,imag in ((1,0),(20,0),(0,1),(1,1),('1/10',10),
                      (-1,1),(-20,1),(-100,1),(-1000,1),(-20,10),(-100,-1)):
        z = acb(arb(real),arb(imag))
        bound = 1/(12*(z.real.max(abs(z.imag))-arb('1/2')))
        remainder = stirling_remainder(z)
        record(f'uniform_Stirling_at_{real}_{imag}',abs(remainder)<bound,
               remainder=str(remainder),majorant=str(bound))
        if z.real<0 and z.imag>0:
            residual = remainder+stirling_remainder(-z)+(1-(2*acb(0,1)*arb.pi()*z).exp()).log()
            record(f'reflection_identity_at_{real}_{imag}',residual.contains(0),residual=str(residual))

    # The modulus-only published expression is not uniform on the whole left
    # half-plane. This does not test or refute Polymath's final numerical bound.
    z = acb(-100,1)
    remainder = stirling_remainder(z)
    modulus_bound = 1/(12*(abs(z)-arb('0.33')))
    record('modulus_only_bound_cannot_be_used_uniformly_on_left',
           remainder.abs_lower()>modulus_bound and abs(remainder.imag)<arb.pi(),
           z=str(z),remainder=str(remainder),modulus_only_bound=str(modulus_bound),
           scope='A control of this displayed domain claim, not an objection to the final Polymath bound.')

    for m,a in ((4,1),(5,0),(400000,0)):
        for sigma in (-100,0,5):
            for height in ('2.0001','240'):
                s = acb(sigma,arb(height))
                alpha = (m*(s+a)/(2*arb.pi())).log()/2-1/(2*(s+a))
                derivative = 1/(2*(s+a))+1/(2*(s+a)**2)
                record(f'alpha_and_derivative_m{m}_sigma{sigma}_T{height}',
                       alpha.imag>0 and abs(derivative)<1/(2*(arb(height)-1)))
                w = (s+a)/2
                record(f'completed_factor_uniformity_m{m}_sigma{sigma}_T{height}',
                       abs(stirling_remainder(w))<1/(6*(arb(height)-1)))
                for n in (1,7):
                    t,ln = arb('1/2'),arb(n).log()
                    exponent1 = t*(alpha-ln)**2/4-s*ln
                    exponent2 = t*alpha**2/4+t*ln**2/4-(s+t*alpha/2)*ln
                    record(f'heat_prefactor_identity_m{m}_sigma{sigma}_T{height}_n{n}',
                           (exponent1-exponent2).contains(0))

    for height in ('2.00000000000000000001','3','240'):
        for time in ('0','1e-30','1/2'):
            for amount in ('1/2','100'):
                T,t,A = map(arb,(height,time,amount))
                # Compare logarithms to avoid exponentiating irrelevant large values.
                exact_log = A/(T-1)-(1-t/(2*(T-1))).log()/2
                upper_log = (A+t/4)/(T-arb('5/4'))
                record(f'Gaussian_majorant_T{height}_t{time}_A{amount}',upper_log>exact_log)

    manuscript = repo/'manuscript/Main_derivatives_interpolation.tex'
    pointer = json.loads((repo/'manuscript/current.json').read_text())
    record('current_manuscript_unchanged',digest(manuscript)==pointer['sha256'])
    sources = [manuscript,repo/'scripts/audit_stirling_rtn.py',
               repo.parent/'PDF/Polymath2019.pdf']
    report = {'status':'passed','precision_bits':ctx.prec,'checks':checks,
        'scope':'Scalar and Acb control points supporting the separately recorded analytic proof audit.',
        'uniformity_proved_by_point_sampling':False,'zero_free_regions_executed':False,
        'manuscript_modified':False,'numerical_parameters_modified':False,
        'sources':[{'path':str(p),'sha256':digest(p)} for p in sources],
        'external_sources':['https://dlmf.nist.gov/5.11.E11','https://dlmf.nist.gov/5.5.E3']}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('x') as stream:json.dump(report,stream,indent=2);stream.write('\n')
    print(json.dumps({'status':'passed','checks':len(checks),'full_region_runs':False,'manuscript_modified':False},indent=2))

if __name__=='__main__':main()
