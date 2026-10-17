"""Arb majorants for e_A+e_B, matching the manuscript's verification section.

The caller chooses Arb precision. This module has no case configuration or
output side effects. These kernels do not certify a zero-free region by
themselves and are not silently substituted into historical proof runs.
"""
from flint import arb


def _ball(value):
    return value if isinstance(value, arb) else arb(str(value))


def _parameters(conductor, x, y, t, cap):
    if not isinstance(conductor, int) or not 3 <= conductor <= 400000:
        raise ValueError('Conductor must be an integer in [3,400000].')
    x, y, t, cap = map(_ball, (x,y,t,cap))
    if not (x >= 480 and y >= 0 and y <= cap and cap > 0 and cap <= 1
            and t >= 0 and t <= arb('1/2')):
        raise ValueError('Require certified X>=480, 0<=y<=cap<=1 and 0<=t<=1/2.')
    return x,y,t,cap


def integral_factor(delta, theta):
    """Return 1+integral_1^delta u^(theta-1) du, including theta=0.

    With z=theta*log(delta), exprel(z)=1F1(1;2;z) is the entire
    continuation of (exp(z)-1)/z. Arb therefore also handles balls
    containing zero without dividing by an interval containing zero.
    """
    delta,theta = map(_ball,(delta,theta))
    log_delta = delta.log()
    return 1 + log_delta * (theta*log_delta).hypgeom_1f1(1,2)


def _g_factor(conductor,x,t,cap,delta):
    a_m = arb('0.002')+arb(conductor).log()/3800
    return (cap*(a_m+(1+arb.pi()*t/(4*x)).log()/2
                 +t*delta.log()/(2*(x-2)))).exp()


def _eta(conductor,x,t,ell,log_n):
    exponent = (t*t*(ell-2*log_n)**2/16+arb(conductor).log()/2250
                +arb('1.3'))/(x-arb('2.5'))
    return exponent.expm1()


def ab_uniform(conductor,x,y,t,cap=1):
    """Closed-form majorant epsilon_AB_local, at the actual ordinate y."""
    x,y,t,cap = _parameters(conductor,x,y,t,cap)
    q = conductor*x/(4*arb.pi())
    ell = q.log()
    delta = (q*(1+arb.pi()*t/(4*x))).sqrt()
    theta = (1-y)/2+(3+y)*t/(2*x*x)
    return (_eta(conductor,x,t,ell,arb(0))
            *(1+_g_factor(conductor,x,t,cap,delta))*integral_factor(delta,theta))


def ab_finite(conductor,x,y,t,nmax,cap=1):
    """Finite positive majorant epsilon_AB_finite; valid when M(x,t)<=nmax.

    That last geometric condition is the caller's responsibility. This
    sum is decreasing in x and y; no monotonicity in t is asserted.
    """
    x,y,t,cap = _parameters(conductor,x,y,t,cap)
    if not isinstance(nmax,int) or nmax < 1:
        raise ValueError('nmax must be a positive integer.')
    q = conductor*x/(4*arb.pi())
    ell = q.log()
    delta = (q*(1+arb.pi()*t/(4*x))).sqrt()
    theta = (1-y)/2+(3+y)*t/(2*x*x)
    total = arb(0)
    for n in range(1,nmax+1):
        log_n = arb(n).log()
        h = (-t*log_n*(ell-log_n)/4).exp()
        total += ((-1+theta)*log_n).exp()*h*_eta(conductor,x,t,ell,log_n)
    return (1+_g_factor(conductor,x,t,cap,delta))*total


def ab_stripe(conductor,x,y_lower,t_start,t_end,nmax,cap=1):
    """Fixed-M stripe bound on [x,x+1] x [y_lower,cap] x [t_start,t_end].

    Apply it to the subset on which nmax is a natural or continued
    truncation. It does not authorize an arbitrary Riemann--Siegel branch.
    """
    x,y_lower,t_end,cap = _parameters(conductor,x,y_lower,t_end,cap)
    t_start = _ball(t_start)
    if not (t_start >= 0 and t_start <= t_end):
        raise ValueError('Require 0<=t_start<=t_end.')
    if not isinstance(nmax,int) or nmax < 1:
        raise ValueError('nmax must be a positive integer.')
    pi = arb.pi()
    ell = (conductor*x/(4*pi)).log()
    theta = (1-y_lower)/2+(3+y_lower)*t_end/(2*x*x)
    delta_box = (conductor*(x+1+pi*t_end/4)/(4*pi)).sqrt()
    total = arb(0)
    for n in range(1,nmax+1):
        log_n = arb(n).log()
        corners = [-tt*log_n*((conductor*xx/(4*pi)).log()-log_n)/4
                   for xx in (x,x+1) for tt in (t_start,t_end)]
        h_exponent = corners[0]
        for corner in corners[1:]:
            h_exponent = h_exponent.max(corner)
        total += ((-1+theta)*log_n).exp()*h_exponent.exp()*_eta(conductor,x,t_end,ell,log_n)
    return (1+_g_factor(conductor,x,t_end,cap,delta_box))*total
