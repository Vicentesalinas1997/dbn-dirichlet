"""Pointwise and ordinate-uniform Arb majorants for the type-C remainder.

These implement the verification section's formulas conditional on its
Riemann--Siegel remainder estimates. Precision is controlled by the caller;
importing this module does not alter global precision or execute a proof run.
"""
from functools import lru_cache
from flint import arb
from .ab_errors import _ball, _parameters


@lru_cache(maxsize=None)
def totient(conductor):
    """Compute phi(m) with exact integer arithmetic."""
    if not isinstance(conductor,int) or not 3 <= conductor <= 400000:
        raise ValueError('Conductor must be an integer in [3,400000].')
    result = remaining = conductor
    p = 2
    while p*p <= remaining:
        if remaining % p == 0:
            result -= result//p
            while remaining % p == 0:
                remaining //= p
        p += 1
    if remaining > 1:
        result -= result//remaining
    return result


def leading_coefficient_bound(conductor,method='logarithmic'):
    """Uniform leading-coefficient bound, not a sample of C0(p)."""
    phi = totient(conductor)
    m,pi = arb(conductor),arb.pi()
    if method == 'coarse':
        return arb('3.33')*m.sqrt()
    if method != 'logarithmic':
        raise ValueError('Choose logarithmic or coarse.')
    # This explicit upper decimal agrees with the preserved GP/Arb sources.
    gamma_upper = arb('0.577215664901533')
    return (pi/(4*m)).exp()*m.sqrt()*(
        phi/(2*arb(2).sqrt()*m)
        +(1+(2*pi*m).log()/2+gamma_upper/2+arb(2).log())/pi
        +arb(2).sqrt()*(-2*pi*m).exp()/(2*pi*pi*m.sqrt()))


def phase_sum(y):
    """Sum of the two sigma-dependent coefficient-error factors."""
    y = _ball(y)
    return (arb(27)/4*(arb(3)**y+arb(3)**(-y))
            +arb(5)/(4*arb(2).sqrt())*(arb(2)**(y/2)+arb(2)**(-y/2)))


def _factors(conductor,x,y,t):
    pi = arb.pi()
    ell = (conductor*x/(4*pi)).log()
    shifted_height = x/2+pi*t/8
    denominator = x/2-arb(5)/4
    v = (shifted_height/arb('7.49')).sqrt()-arb(3)/2
    if not v > 0:
        raise ValueError('The remainder denominator must be strictly positive.')
    exponent = ((ell*ell+pi*pi/4).sqrt()/4+arb('1.54'))/(x-arb('2.5'))
    prefactor = (exponent-t*ell*ell/16
                 -(1+y)*(conductor*shifted_height/(2*pi)).log()/4).exp()
    return denominator,v,prefactor


def c_pointwise(conductor,x,y,t,method='logarithmic'):
    """Sigma-separated epsilon_C_local at the actual ordinate y."""
    x,y,t,_ = _parameters(conductor,x,y,t,1)
    denominator,v,prefactor = _factors(conductor,x,y,t)
    lp = (12*((1+y)/2)**2+13)/(24*denominator)
    lm = (12*((1-y)/2)**2+13)/(24*denominator)
    return prefactor*(
        leading_coefficient_bound(conductor,method)*(lp.exp()+lm.exp())
        +2*totient(conductor)/(5*v)*(2/denominator).exp()*phase_sum(y))


def c_uniform(conductor,x,y_lower,t,cap=1,method='logarithmic'):
    """Envelope for every ordinate y_lower<=y<=cap.

    This retains the historically implemented independent endpoint choices:
    the power and lambda_minus at y_lower, lambda_plus and S at cap.
    It can be coarser than the decreasing pointwise bound at y_lower.
    """
    x,y_lower,t,cap = _parameters(conductor,x,y_lower,t,cap)
    denominator,v,prefactor = _factors(conductor,x,y_lower,t)
    lp = (12*((1+cap)/2)**2+13)/(24*denominator)
    lm = (12*((1-y_lower)/2)**2+13)/(24*denominator)
    return prefactor*(
        leading_coefficient_bound(conductor,method)*(lp.exp()+lm.exp())
        +2*totient(conductor)/(5*v)*(2/denominator).exp()*phase_sum(cap))


def c_time_cell(conductor,x_lower,y_min,t_start,t_end,cap=1,method='logarithmic'):
    """Whole-cell upper bound, using earliest time and the supplied minimum y.

    The caller must establish x>=x_lower and y>=y_min on the complete cell.
    In a moving barrier y_min is Y(t_end), not Y(t_start). No monotonicity
    of the composite path t -> C(x,Y(t),t) is assumed.
    """
    t_start,t_end = map(_ball,(t_start,t_end))
    if not (t_start >= 0 and t_start <= t_end and t_end <= arb('1/2')):
        raise ValueError('Require certified 0<=t_start<=t_end<=1/2.')
    return c_uniform(conductor,x_lower,y_min,t_start,cap,method)
