#!/usr/bin/env python3
"""Control points for the separate analytic integral-remainder audit.

These checks do not prove a continuous-domain estimate by sampling, recompute
zero-free regions, or independently certify the published auxiliary line bounds.
The proof review and the exact scope are in docs/formula-audit-integral-remainder.md.
"""
from pathlib import Path
import argparse
import hashlib
import json
import sys
from flint import acb, arb, ctx

repo = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(repo/'src'))
from verification.characters import kronecker


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error('Choose a new output path; recorded audit files are not overwritten.')
    ctx.prec = 256
    checks = []

    def record(name, condition, **data):
        checks.append({'check': name, 'passed': bool(condition), **data})
        if not condition:
            raise ArithmeticError('Failed audit control: '+name)

    pi, ii = arb.pi(), acb(0, 1)
    h0 = arb('3/2')-arb(2).log()
    record('coefficient_common_constant_at_worst_conductor',
           ((2*pi/(3*h0)).sqrt()+4*(2*pi).sqrt())/(4*pi*(arb('7.49')*h0).sqrt()) < arb('2/5'))
    record('common_scale_is_weaker', arb('7.49')*h0 > 1)
    pref = arb('9.58')/arb('7.49')*(1/(2*pi**arb('3/2')*(arb('0.43')*3).sqrt())+4/pi**arb('5/2'))
    record('RS_common_prefactor_at_worst_conductor', pref < arb('2/5'), upper=str(pref))
    record('positive_sigma_RS_factor', 2*arb(2).sqrt() < 9)
    record('negative_sigma_RS_factor', arb('5.79')/arb('7.49') < 1)
    record('E1_exponential_factor', (arb(9).log()**2/8).exp() < 2)
    record('E2_exponential_factor', (arb(2).log()**2/8).exp() < arb('8/7'))
    record('E3_absorption', arb('8/7')+arb('1/16') < arb('5/4'))
    record('E1_square_completion_numerator', arb('13/24')+arb('625/512') < 2)
    record('minimum_q_and_cutoff', (arb(240)/arb('7.49')).sqrt() > 5 and arb(240)/arb('7.49') > 31)

    # Source controls only: the global h,G,Q and integral(G) bounds are cited
    # from the proof of Arias de Reyna, Theorem 4.2, not inferred from this grid.
    for y in ('-50', '-6.4', '-1', '-1/2', '0', '0.3', '1', '6.4', '50'):
        zeta = arb('1/2')+(pi*ii/4).exp()*arb(y)
        f = -(1-zeta).log()/zeta**2-1/zeta-arb('1/2')
        h = 1+f.real
        G = 1/(abs(zeta)**2*h)
        Q = abs(1-zeta)**2*G
        record('AR_line_control_y'+y, h > arb('0.43') and G < arb('7.49') and Q < arb('5.79'))

    for d in (-3, -4, 5, -7, -8, 8, 12, 97):
        m, a = abs(d), int(d < 0)
        gauss = sum((kronecker(d, n)*(-2*pi*ii*n/m).exp() for n in range(1, m+1)), acb(0))
        record(f'negative_exponent_Gauss_sum_d{d}', (gauss-(-ii)**a*arb(m).sqrt()).contains(0))
        rho = (-ii*pi*a/4).exp()*arb(m).sqrt().sqrt()/gauss.sqrt()
        record(f'Siegel_phase_normalization_d{d}', (rho-1).contains(0))

        def kernel(z):
            return pi/(2*m)*sum((kronecker(d, n)*(-ii*pi*n*n/m).exp()
                                 *((pi*(z-n)/(2*m)).cos()/(pi*(z-n)/(2*m)).sin())
                                 for n in range(1, 2*m+1)), acb(0))

        phi = sum(kronecker(d, n) != 0 for n in range(1, m+1))
        for imag in ('0.3', '-0.3'):
            z = acb(arb('0.7'), arb(imag))
            record(f'kernel_quasiperiodicity_d{d}_imag{imag}',
                   (kernel(z+m)-(-1)**m*kernel(z)).contains(0))
            # Match the physical contour Im z=m*x/(2*sqrt(2)).
            xabs = 2*arb(2).sqrt()*abs(z.imag)/m
            bound = arb(phi)/m*(pi+4*arb(2).sqrt()/xabs)
            record(f'kernel_majorant_control_d{d}_imag{imag}', abs(kernel(z)) < bound)

    for height in ('240', '10000000'):
        for time in ('0.000001', '1/2'):
            T, t = arb(height), arb(time)
            S = T+pi*t/8-1
            den = T-arb('5/4')
            for sigma in ('0', '1/2', '1'):
                sig = arb(sigma)
                eps_log = arb('5/12')/S+sig**2/(2*S-t)-(1-t/(2*S)).log()/2
                majorant_log = (12*sig**2+13)/(24*den)
                record(f'leading_heat_error_T{height}_t{time}_sigma{sigma}', eps_log < majorant_log)
                record(f'rational_leading_error_T{height}_t{time}_sigma{sigma}',
                       majorant_log.expm1() < (12*sig**2+14)/(24*den))
                for lam in (arb(9).log(), -arb(2).log()):
                    # Independently expand the quadratic Gaussian exponent.
                    qa, qb = 1/t-1/(2*S), 2*sig/t+lam
                    raw = arb('5/12')/S-sig**2/t+qb**2/(4*qa)-(t*qa).log()/2
                    completed = lam*sig+t*lam**2/4+arb('5/12')/S+(sig+t*lam/2)**2/(2*S-t)-(1-t/(2*S)).log()/2
                    record(f'Gaussian_square_identity_T{height}_t{time}_sigma{sigma}_lambda{lam}',
                           (raw-completed).contains(0))
                    record(f'Gaussian_exponential_majorant_T{height}_t{time}_sigma{sigma}_lambda{lam}',
                           completed < lam*sig+t*lam**2/4+2/den)
            for u in (-1000, -1, 0, 1, 1000):
                before = arb(u)**2/(4*S)+abs(arb(u))/(2*(S+1))+1/(6*S)
                after = (arb(u)**2/2+arb('5/12'))/S
                record(f'Taylor_error_majorant_T{height}_t{time}_u{u}', before < after)

    for qint in (6, 10, 20):
        q, cutoff = arb(qint), qint*qint
        finite = sum(((arb(j+1)/2).gamma()/q**j for j in range(1, cutoff+2)), arb(0))
        record(f'finite_Gamma_sum_q{qint}', finite < 1/(q-arb('3/2')))
        positive = arb('9/8')/q+pi.sqrt()/(2*q**2)
        record(f'positive_part_sum_q{qint}', positive < arb('9/8')/(q-arb('3/2')))
        record(f'tail_geometric_absorption_q{qint}', q**(-(cutoff+1))/(q-1) < 1/(32*(q-arb('3/2'))))

    for j in (32, 33, 64, 100, 1000):
        exponent = (arb(j+1)/2).lgamma()-(j-4)**2+(j-4)
        record(f'negative_real_part_tail_j{j}', exponent < 0)

    manuscript = repo/'manuscript/Main_derivatives_interpolation.tex'
    pointer = json.loads((repo/'manuscript/current.json').read_text())
    record('current_manuscript_matches_pointer', digest(manuscript) == pointer['sha256'])
    paths = [manuscript, Path(__file__), repo/'src/verification/characters.py']
    report = {'status': 'passed', 'precision_bits': ctx.prec, 'checks': checks,
              'scope': 'Supporting scalar identities and control points; analytic review is separate.',
              'global_AR_line_bounds_independently_certified': False,
              'uniformity_proved_by_point_sampling': False,
              'zero_free_regions_executed': False, 'numerical_parameters_modified': False,
              'sources': [{'path': str(p.relative_to(repo)), 'sha256': digest(p)} for p in paths]}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('x') as stream:
        json.dump(report, stream, indent=2)
        stream.write('\n')
    print(json.dumps({'status': 'passed', 'controls': len(checks), 'precision_bits': ctx.prec,
                      'full_region_runs': False}, indent=2))


if __name__ == '__main__':
    main()
