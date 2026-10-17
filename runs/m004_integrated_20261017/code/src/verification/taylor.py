"""Explicit-case Acb Taylor evaluator for the finite polynomial f_{t,M}.

The E=50 construction follows the preserved evaluator. Configuration and
precision are supplied by the caller; importing this module runs no case.
The direct finite-sum comparison is a diagnostic, not the remainder proof.
"""
import math
from flint import acb, acb_poly, arb
from .characters import character_values

E_TERMS = 50
ETA_NUM = '1e-8'
I = acb(0,1)


def add_complex_error(value, error):
    radius = arb(0,error)
    return acb(value.real+radius,value.imag+radius)


class TaylorEvaluator:
    def __init__(self, conductor, discriminant, x, nmax):
        self.m,self.a,self.x,self.nmax = conductor,int(discriminant<0),x,nmax
        self.lookup = [0]+[int(v) for v in character_values(discriminant,conductor-1)]
        self.n0 = (nmax+1)//2
        self.log_n0 = arb(self.n0).log()
        self.s0 = (1-I*acb(x+arb('1/2')))/2
        self.cache = {}
        self.table = [[acb(0) for _ in range(E_TERMS)] for _ in range(E_TERMS)]
        for n in range(1,nmax+1):
            chi = self.lookup[n%conductor]
            if not chi:
                continue
            ln = arb(n).log()
            ell = ln-self.log_n0
            base = chi*(-self.s0*ln).exp()
            linear,quadratic = [arb(1)],[arb(1)]
            for j in range(1,E_TERMS):
                linear.append(linear[-1]*ell/j)
                quadratic.append(quadratic[-1]*ell*ell/(4*j))
            for j in range(E_TERMS):
                factor = base*linear[j]
                for k in range(E_TERMS):
                    self.table[j][k] += factor*quadratic[k]

    def alpha(self,s):
        return (self.m*(s+self.a)/(2*arb.pi())).log()/2-1/(2*(s+self.a))

    def log_mt(self,s,t):
        w = s+self.a
        return (t*self.alpha(s)**2/4+(2*arb.pi()).log()/2
                +w*(arb(self.m)/arb.pi()).log()/2+(w-1)*(w/2).log()/2-w/2)

    def polynomial(self,t,key):
        # A node key is local to one run and identifies its actual Arb time.
        if key not in self.cache:
            self.cache[key] = acb_poly([
                sum((self.table[j][k]*t**k for k in range(E_TERMS)),acb(0))
                for j in range(E_TERMS)])
        return self.cache[key]

    def evaluate(self,x,y,t,key):
        poly = self.polynomial(t,key)
        sp,sm = (1+acb(y)-I*acb(x))/2,(1-acb(y)+I*acb(x))/2
        stars = (sp+t*self.alpha(sp)/2,(sm+t*self.alpha(sm)/2).conjugate())
        values = []
        for star in stars:
            shift = self.s0-star+t*self.log_n0/2
            prefactor = ((self.s0-star)*self.log_n0+t*self.log_n0**2/4).exp()
            values.append(prefactor*poly(shift))
        gamma = (self.log_mt(sm,t)-self.log_mt(sp,t)).exp()
        return values[0]+gamma*values[1].conjugate()

    def remainder(self,t0):
        n0,pi = self.n0,arb.pi()
        shift = arb(2).sqrt()/2+9*t0/16
        ratio = (self.m*self.x/(4*pi)).sqrt()/n0
        gamma = (arb('0.002')+arb(self.m).log()/3800).exp()
        checks = {
            'log_n0_below_8':self.log_n0<8,
            'delta0_over_n0_above_3_over_2':ratio>arb('3/2'),
            'delta0_over_n0_below_11_over_5':ratio<arb('11/5'),
            'centered_shift_below_1':shift<1,
            'lambda_below_8':t0*self.log_n0**2/4<8,
            'mu_below_8':shift*self.log_n0<8,
            'real_alpha_gap_positive':arb(3).log()-arb(2).log()-2/(self.x-2)>0,
            'global_gamma_bound_below_2':gamma<2,
            'M_between_10_and_5000':10<=self.nmax<=5000,
        }
        if not all(checks.values()):
            raise ArithmeticError('Unproved Taylor remainder hypotheses: '+str(checks))
        error = 3*self.nmax*arb(n0).sqrt()*arb(8).exp()*2*arb(8)**E_TERMS/math.factorial(E_TERMS)
        if not (error<arb('3e-10') and error<arb(ETA_NUM)):
            raise ArithmeticError('Taylor remainder exceeds the declared allowance.')
        return error,{k:bool(v) for k,v in checks.items()}

    def direct_comparison(self,t0,y0,cap,error):
        discrepancies = []
        for y in (y0,(y0+cap)/2,cap):
            sp,sm = (1+acb(y)-I*acb(self.x))/2,(1-acb(y)+I*acb(self.x))/2
            ap,am = sp+t0*self.alpha(sp)/2,sm+t0*self.alpha(sm)/2
            first,second = acb(0),acb(0)
            for n in range(1,self.nmax+1):
                chi = self.lookup[n%self.m]
                if chi:
                    ln = arb(n).log()
                    first += chi*(t0*ln**2/4-ap*ln).exp()
                    second += chi*(t0*ln**2/4-am*ln).exp()
            direct = first+(self.log_mt(sm,t0)-self.log_mt(sp,t0)).exp()*second
            diff = (direct-self.evaluate(self.x,y,t0,'direct-final-time')).abs_upper()
            if not diff<error:
                raise ArithmeticError('Direct finite-sum diagnostic exceeds the Taylor bound.')
            discrepancies.append(diff)
        return str(max(discrepancies))
