"""Independent endpoint evaluation of the formal mirrored ReLU boundary-layer projection."""
import argparse
import csv
import math
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

from kernel_reference import gram, weight


@dataclass(frozen=True)
class ScalarInterval:
    """Primitive parametrized by x=exp(-lambda1*t), a decreasing clock."""
    begin: float
    end: float
    power: float
    # Two primitives (left/right): c*x**power+d*x. Difference gives displacement.
    terms: tuple

    def displace(self, side, a, b):
        c,d=self.terms[side]
        return c*(a**self.power-b**self.power)+d*(a-b)

    def step(self, z, branch, reverse=False, release="right"):
        a,b=(self.end,self.begin) if reverse else (self.begin,self.end)
        left,right=(branch*self.displace(i,a,b) for i in (0,1))
        if z == 0.:
            if left < 0 < right:  # possible repelling release
                return {"left":left, "right":right, "stick":0.}[release]
            return min(0.,left)+max(0.,right)
        inside=int(z>0)
        move=right if inside else left
        endpoint=z+move
        if (endpoint>=0 if inside else endpoint<=0):
            return endpoint
        # On collision, an attracting interval carries the particle to its end at zero.
        if left>=0 and right<=0:
            return 0.
        def at(value):
            return z+branch*self.displace(inside,a,value)
        root=brentq(at,min(a,b),max(a,b),xtol=5e-324,rtol=1e-14,maxiter=256)
        return branch*self.displace(1-inside,root,b)


def endpoint_intervals(l0,l1,cosine,alpha,n):
    # u=alpha e1 - s/2 and u+s=alpha e1+s/2, with s=(e0+cos(theta)e1)/N.
    rates=((-0.5/n, alpha-cosine/(2*n)), (0.5/n,alpha+cosine/(2*n)))
    power=l0/l1
    cuts={0.,1.}
    for c,d in rates:
        if c*d<0 and power!=1:
            log_x=math.log(-d/c)/(power-1)
            if -740<log_x<0:
                cuts.add(math.exp(log_x))
    cuts=sorted(cuts,reverse=True)
    terms=tuple((c/l0,d/l1) for c,d in rates)
    return [ScalarInterval(a,b,power,terms) for a,b in zip(cuts,cuts[1:])]


def face_integral(intervals,release="right",tol=1e-11):
    # Retain the preimages of every face at interval boundaries. Forward clamp
    # can collapse a whole interval of initial points onto zero.
    cuts={0.}
    for branch in (1,-1):
        for end in range(1,len(intervals)+1):
            for backward_release in ("left","right"):
                z=0.
                for phase in reversed(intervals[:end]):
                    z=phase.step(z,branch,True,backward_release)
                cuts.add(z)
    moves=[sum(v.displace(i,v.begin,v.end) for v in intervals) for i in (0,1)]
    bound=sum(max(abs(v.displace(i,v.begin,v.end)) for i in (0,1)) for v in intervals)
    cuts.update((-bound,bound))
    cuts=sorted(cuts)
    def integrand(z):
        endpoints=[]
        for branch in (1,-1):
            v=z
            for phase in intervals:
                v=phase.step(v,branch,release=release)
            endpoints.append(abs(v))
        return (1. if z>0 else -1.)*moves[int(z>0)]-(endpoints[0]-endpoints[1])/2
    result=error=0
    for a,b in zip(cuts,cuts[1:]):
        if 2*bound*(b-a) < tol*1e-3/len(cuts):
            # The integrand magnitude is at most twice the travel bound.
            error += 2*bound*(b-a)
            continue
        val,err=quad(integrand,a,b,epsabs=tol/(len(cuts)-1),epsrel=tol,limit=150)
        result+=val
        error+=err
    return result,error


def projection(n,tau,target,release="right",tol=1e-11):
    grid=gram(n,tau,"relu")[0]/n
    l0,l1=np.fft.rfft(grid)[:2].real
    b=weight(n,tau,"relu")
    total=error=0.
    # Reflection exchanges orientations. Summing both explicitly tests the symmetry.
    for i in range(n):
        angle=2*np.pi*i/n
        c=np.cos(angle) if target=="1+cos" else 0.
        for sign in (1,-1):
            alpha=(c+sign*np.tan(np.pi/n)*np.sin(angle)/n)/4 if target=="1+cos" else 0.
            if n==3 and abs(alpha)<1e-14:
                alpha=0.  # the trigonometric expression cancels exactly for these faces
            segments=endpoint_intervals(l0,l1,c,alpha,n)
            value,err=face_integral(segments,release,tol)
            total+=value
            error+=err
    factor=tau**2*b*n/(2*np.pi)
    return factor*total,factor*error


def constant(n,tau):
    l0=gram(n,tau,"relu")[0].mean()
    return tau**2*weight(n,tau,"relu")/(8*np.pi*l0*l0)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--ns",nargs="+",type=int,default=[3,5,7,9,11,15])
    p.add_argument("--taus",nargs="+",type=float,default=[.25,.5,1.,2.,4.])
    p.add_argument("--output",type=Path,default=Path("results/kink_projection.csv"))
    args=p.parse_args()
    with args.output.open("x",newline="") as out:
        w=csv.writer(out)
        w.writerow(("n","tau","target","single","quad_error_estimate","repelling_stick","constant_formula"))
        for n in args.ns:
            for tau in args.taus:
                for target in ("constant","1+cos"):
                    value,err=projection(n,tau,target)
                    stick=(projection(n,tau,target,"stick")[0] if n==3 and target=="1+cos" else value)
                    check=constant(n,tau) if target=="constant" else ""
                    if check!="":
                        np.testing.assert_allclose(value,check,rtol=1e-12)
                    w.writerow((n,tau,target,value,err,stick,check))
                    out.flush()


if __name__=="__main__":
    main()
