"""Arb derivative and interpolation bounds for fixed Dirichlet polynomials.

Precision belongs to the caller. These functions neither run a zero-free
verification nor replace any preserved historical program.
"""
from flint import arb
from .ab_errors import _ball, _parameters


def derivative_bounds_box(conductor, x, y_lower, t_start, t_end, nmax,
                          cap=1, width=1):
    """Bound |d_z f_{t,M}| and |d_t f_{t,M}| on an enclosing box.

    The box is [x,x+width] x [y_lower,cap] x [t_start,t_end].
    Only nmax<=conductor*x/(4*pi) is needed; nmax need not equal the
    natural Riemann--Siegel truncation throughout the enclosing box.
    """
    x,y_lower,t_end,cap = _parameters(conductor,x,y_lower,t_end,cap)
    t_start,width = map(_ball,(t_start,width))
    if not (t_start >= 0 and (t_start <= t_end or t_start.overlaps(t_end))
            and width > 0 and width <= 1):
        raise ValueError('Require 0<=t_start<=t_end and 0<width<=1.')
    # Identical rational endpoints can have tiny, overlapping rounding balls.
    # Their hull is a valid enclosing time interval, including a single time.
    t_start,t_end = t_start.min(t_end).lower(),t_start.max(t_end).upper()
    if not isinstance(nmax,int) or nmax < 1:
        raise ValueError('nmax must be a positive integer.')
    pi = arb.pi()
    q = conductor*x/(4*pi)
    if not nmax <= q:
        raise ValueError('Require a certified nmax<=conductor*x/(4*pi).')
    ell = q.log()
    a = (conductor*(x+width)/(4*pi)).log()+pi/2+4/(x-2)
    c = arb('1/2')+t_end/(4*(x-2))
    d = pi/2+4/(x-2)
    am = arb('0.002')+arb(conductor).log()/3800
    log_m = arb(nmax).log()
    dz,dt = arb(0),arb(0)
    for n in range(1,nmax+1):
        ln = arb(n).log()
        plus,gamma = [],[]
        for y in (y_lower,cap):
            for t in (t_start,t_end):
                sigma = (1+y)/2+t*ell/4-(3+y)*t/(2*x*x)
                weight = t*ln*ln/4-sigma*ln
                plus.append(weight)
                gamma.append(weight+y*(am-ell/2+ln)+t*y*log_m/(2*(x-2)))
        pmax,gmax = plus[0],gamma[0]
        for p,g in zip(plus[1:],gamma[1:]):
            pmax,gmax = pmax.max(p),gmax.max(g)
        wp,wg = pmax.exp(),gmax.exp()
        dz += c*wp*ln+wg*(t_end*ln/(4*(x-2))+c*a)
        dt += (wp*ln*(a-ln)+wg*(ln*(a-ln)+(a-pi/2)*d))/4
    return dz,dt


def spatial_interpolation_bound(dz, segments, max_side_length=1):
    """Nearest-vertex error on sides split into equal segments."""
    dz,length = map(_ball,(dz,max_side_length))
    if not isinstance(segments,int) or segments < 1:
        raise ValueError('segments must be a positive integer.')
    if not (dz >= 0 and length >= 0 and length <= 1):
        raise ValueError('Require dz>=0 and 0<=max_side_length<=1.')
    return dz*length/(2*segments)


def boundary_speed(y0, t0, t_right, cap=1, fixed_box=False):
    """Conservative speed of affine boundary vertices over a time cell.

    For moving bounds Y and U, both vertical speeds increase in time;
    Y<=U makes 1/Y(t_right) the larger speed. Clipped x-edges have
    speed at most pi/4, including at their Lipschitz switching points.
    """
    y0,t0,t_right,cap = map(_ball,(y0,t0,t_right,cap))
    if not (y0 > 0 and cap > 0 and cap <= 1 and t0 >= 0
            and t_right >= 0 and t_right <= arb('1/2')
            and y0*y0+2*t0 < cap*cap):
        raise ValueError('Require a strictly admissible positive lower ordinate and time.')
    if fixed_box:
        return arb.pi()/4
    square = y0*y0+2*(t0-t_right)
    if not square > 0 or not cap*cap-2*t_right > 0:
        raise ValueError('Both moving ordinates must remain strictly positive.')
    y_right = square.sqrt()
    return arb.pi()/4+1/y_right


def temporal_interpolation_bound(dz, dt_function, duration, speed):
    """Chain-rule bound (dt_function+speed*dz)*duration."""
    dz,dt_function,duration,speed = map(_ball,(dz,dt_function,duration,speed))
    if not all(v >= 0 for v in (dz,dt_function,duration,speed)):
        raise ValueError('All derivative, time and speed bounds must be nonnegative.')
    return (dt_function+speed*dz)*duration


def certified_truncation_range(conductor, x, width, t_end):
    """Prove the first and last natural M without floating-point floors.

    A ball meeting an integer is inconclusive: raise rather than silently
    selecting one side. Exact integer boundaries require separate treatment.
    """
    x,_,t_end,_ = _parameters(conductor,x,0,t_end,1)
    width = _ball(width)
    if not (width > 0 and width <= 1):
        raise ValueError('Require 0<width<=1.')
    lower = (conductor*x/(4*arb.pi())).sqrt()
    upper = (conductor*(x+width+arb.pi()*t_end/4)/(4*arb.pi())).sqrt()
    first,last = lower.floor().unique_fmpz(),upper.floor().unique_fmpz()
    if first is None or last is None:
        raise ArithmeticError('A truncation endpoint is not separated from an integer.')
    return int(first),int(last)


def active_stripes(conductor, x, width, t_end):
    """Enclose every positive-width active time interval of a fixed-M stripe.

    Reject an undecidable zero-length interval instead of dropping it using
    a numerical tolerance. This is geometry only, not a zero-free certificate.
    """
    first,last = certified_truncation_range(conductor,x,width,t_end)
    x,width,t_end = map(_ball,(x,width,t_end))
    result = []
    for nmax in range(first,last+1):
        lo = (16*arb(nmax)**2/conductor-4*(x+width)/arb.pi()).max(arb(0))
        hi = (16*arb(nmax+1)**2/conductor-4*x/arb.pi()).min(t_end)
        if hi > lo:
            result.append({'M':nmax,'t_start':lo,'t_end':hi})
        elif hi <= lo:
            continue
        else:
            raise ArithmeticError('An active-stripe endpoint needs an exact boundary decision.')
    return result
