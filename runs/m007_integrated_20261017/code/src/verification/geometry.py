"""Certified fixed-M coverage and symbolic endpoint anchors.

An undecidable ordering is an inconclusive check, never a discarded stripe.
Printed GP endpoint coordinates are not used to establish coverage.
"""
from dataclasses import dataclass
from fractions import Fraction
from flint import arb
from .derivatives import active_stripes


def rational(text):
    return Fraction(str(text).replace(' ','').replace('E','e'))


@dataclass
class TimeNode:
    value: arb
    anchor: str
    exact: str | None = None


class BarrierGeometry:
    def __init__(self,config):
        from .characters import fundamental_discriminants
        self.m,self.d = int(config['m']),int(config['d'])
        if (self.m,self.d) not in set(fundamental_discriminants(self.m)):
            raise ValueError('A fundamental discriminant with m=|d| is required.')
        if any(rational(config[k]).denominator!=1 for k in ('m','d')):
            raise ValueError('m and d must be integers.')
        self.x,self.y0,self.t0 = [arb(str(config[k])) for k in ('X','y0','t0')]
        self.cap = arb(str(config.get('D_cap','1')))
        if 'D' in config and rational(config['D'])!=rational(config.get('D_cap','1')):
            raise ValueError('D and D_cap disagree.')
        if not (3<=self.m<=400000 and self.x>=480 and self.y0>0 and self.t0>0
                and self.t0<=arb('1/2') and self.cap>0 and self.cap<=1
                and self.y0**2+2*self.t0<self.cap**2):
            raise ValueError('The positive-time strip parameters are not strictly admissible.')
        self.fixed = config.get('geometry_mode','moving_strip')=='fixed_box'
        if config.get('geometry_mode','moving_strip') not in ('fixed_box','moving_strip'):
            raise ValueError('Unsupported barrier geometry.')
        self.width = arb(1) if self.fixed else (self.cap**2-self.y0**2).sqrt()
        self.config = config

    def stripes(self):
        return active_stripes(self.m,self.x,self.width,self.t0)

    def mesh(self,stripe,rows):
        if len(rows)<2 or any(int(row['j'])!=j for j,row in enumerate(rows)):
            raise ValueError('Each stripe needs consecutive time indices and at least two endpoints.')
        lo,hi = stripe['t_start'],stripe['t_end']
        # The actual stripe formulas, rather than rounded GP endpoints, fix
        # the two anchors. All intermediate printed times are exact rationals.
        first = TimeNode(lo,'start')
        last = TimeNode(hi,'end')
        nodes = [first]
        for row in rows[1:-1]:
            exact = rational(row['t'])
            value = arb(str(exact))
            if not (value>nodes[-1].value and value<hi):
                raise ValueError('An interior mesh time is outside or not separated inside its stripe.')
            nodes.append(TimeNode(value,'interior',str(exact)))
        if not hi>nodes[-1].value:
            raise ValueError('The final time node is not separated from its predecessor.')
        nodes.append(last)
        return nodes

    def rectangle(self,nmax,node):
        t,pi = node.value,arb.pi()
        raw_open = 16*arb(nmax)**2/self.m-4*(self.x+self.width)/pi
        raw_close = 16*arb(nmax+1)**2/self.m-4*self.x/pi
        # At a newly opening or closing stripe, use its exact identity.
        # Repeated interval subtraction must not decide its zero width.
        if node.anchor=='start' and raw_open>0:
            left = right = self.x+self.width
        elif node.anchor=='end' and raw_close<self.t0:
            left = right = self.x
        else:
            left = self.x.max(4*pi*nmax*nmax/self.m-pi*t/4)
            right = (self.x+self.width).min(4*pi*(nmax+1)**2/self.m-pi*t/4)
            if not right>left:
                raise ArithmeticError('Unresolved rectangle width; no tolerance is used.')
        if self.fixed:
            low,high = self.y0,self.cap
        else:
            low = (self.y0**2+2*(self.t0-t)).sqrt()
            high = (self.cap**2-2*t).sqrt()
            if node.anchor=='start' and raw_open<0:
                high = self.cap  # t=0 exactly
            if node.anchor=='end' and raw_close>self.t0:
                low = self.y0  # t=t0 exactly
        if not high>low:
            raise ArithmeticError('Unresolved rectangle height.')
        return left,right,low,high


def require_stripe_coverage(expected,reported):
    wanted = {stripe['M'] for stripe in expected}
    found = set(reported)
    if wanted!=found:
        raise ValueError(f'Incomplete stripe coverage; missing={sorted(wanted-found)}, extra={sorted(found-wanted)}.')


def polygon_points(rectangle,nseg):
    left,right,low,high = rectangle
    if nseg<1:
        raise ValueError('At least one spatial segment is required.')
    points = []
    for side in range(4):
        for j in range(nseg):
            u = arb(j)/nseg
            if side==0: point = ((1-u)*left+u*right,low)
            elif side==1: point = (right,(1-u)*low+u*high)
            elif side==2: point = ((1-u)*right+u*left,high)
            else: point = (left,(1-u)*high+u*low)
            points.append(point)
    return points
