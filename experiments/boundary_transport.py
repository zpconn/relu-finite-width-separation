"""Mirrored boundary-layer coefficient for a constant plus a first-harmonic target.

The integrator resolves one-sided backward characteristics in the rescaled
initial normal coordinate. It computes a coefficient of the boundary model;
the passage from the finite network to that model is a distinct limit.
"""
import argparse
import csv
from dataclasses import dataclass
from math import copysign, pi
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq


@dataclass(frozen=True)
class Velocity:
    # z=exp(-min(lambda0,lambda1)*t); v(z)=constant+power*z**exponent
    constant: float
    power: float
    exponent: float

    def __call__(self,z):
        return self.constant+self.power*z**self.exponent

    def integral(self,lo,hi):
        p=self.exponent+1.
        return self.constant*(hi-lo)+self.power*(hi**p-lo**p)/p

    def switch(self):
        if self.exponent>1e-14 and self.power:
            r=-self.constant/self.power
            if 0<r<1:
                return r**(1/self.exponent)
        return None

    def switches(self):
        root=self.switch()
        return [] if root is None else [root]

    def add(self,other):
        return Velocity(self.constant+other.constant,self.power+other.power,self.exponent)


class Interface:
    def __init__(self,off,self_kick):
        self.off=off
        self.self_kick=self_kick
        self.on=off.add(self_kick)
        self.cuts=sorted(set(off.switches()+self.on.switches()))

    def inverse(self,z,branch,upper):
        """Initial rightmost/leftmost label ending at the interface at time z."""
        x=0.
        lo=z
        for hi in [*self.cuts,1.]:
            if hi<=lo: continue
            mid=(lo+hi)/2
            # Backwards corresponds to increasing z and reversed velocities.
            vl=-branch*self.off(mid)
            vr=-branch*self.on(mid)
            if x==0:
                if vl>=0 and vr<=0:
                    lo=hi
                    continue
                if vl<=0 and vr>=0:
                    right=upper
                else:
                    right=vr>0
            else:
                right=x>0
            vel=self.on if right else self.off
            new=x-branch*vel.integral(lo,hi)
            if x!=0 and (new<0 if right else new>0):
                if (vl>=0 and right) or (vr<=0 and not right):
                    new=0.
                else:
                    hit=brentq(lambda v:x-branch*vel.integral(lo,v),lo,hi,xtol=5e-15)
                    other=self.off if right else self.on
                    new=-branch*other.integral(hit,hi)
            x,lo=new,hi
        return x

    def defects(self,z):
        first=second=0.
        for branch in (-1.,1.):
            right=self.inverse(z,branch,True)
            # Forward trapping is necessary for mass to sit at zero for a
            # positive time interval. Outside a trap the inverse is single-valued.
            if branch*self.off(z)>0 and branch*self.on(z)<0:
                left=self.inverse(z,branch,False)
                gate=-self.off(z)/self.self_kick(z)
                atom=max(0.,right-left)
            else:
                gate=atom=0.
            first+=-right+atom*gate
            second+=-right+atom*gate*gate
        return first,second

    def integrand(self,z):
        u=self.off(z)
        s=self.self_kick(z)
        d1,d2=self.defects(z)
        return (.5*s-u)*d1-s*d2


def grid_kernel(n,tau):
    angles=np.arange(n)*2*np.pi/n
    theta=np.minimum(angles,2*np.pi-angles)
    K=(np.sin(theta)+(1+tau)*(pi-theta)*np.cos(theta))/(2*pi)
    return angles, K.mean(), np.mean(K*np.cos(angles))


def symmetric_integral(s,stick):
    cut=s.switch()
    if cut is None:
        total=s.integral(0.,1.)
        return total*abs(total)/8.
    early=s.integral(cut,1.)
    late=s.integral(0.,cut)
    new_mass=max(0.,abs(late)-abs(early))
    baseline=(early*abs(early)+copysign(new_mass**2,late))/8.
    return baseline+(abs(early)*late/4. if stick else 0.)


def coefficient(n,tau,mean=1.,cosine=1.,sine=0.,tol=3e-9,stick=False):
    if n<3 or n%2!=1 or tau<=0: raise ValueError('Odd n>=3 and tau>0 are required.')
    angles,lam0,lam1=grid_kernel(n,tau)
    projection=(2+tau)/(pi*pi*lam0)
    rate=min(lam0,lam1)
    exponent=max(lam1,lam0)/rate-1.
    def velocity(c,h):
        a,b=(c,h) if lam0<=lam1 else (h,c)
        return Velocity(a/rate,b/rate,exponent)
    harmonics=cosine*np.cos(angles)+sine*np.sin(angles)
    total=error=0.
    switches=0
    for i in range(n):
        s=velocity(mean/n,harmonics[i]/n)
        for direction in (-1,1):
            # Exactly (N-1)/2 active nodes on each side of this grid normal.
            idx=(i+direction*np.arange(1,(n+1)//2))%n
            weights=np.cos(angles[idx]-angles[i])
            u=velocity(-mean/(2*n), np.dot(weights,harmonics[idx])/n)
            # Exact simultaneous reversal on a symmetric face. Roundoff can
            # split a true double root into a spurious microscopic interval.
            if abs(2*u.power+s.power)+abs(2*u.constant+s.constant) <= 2e-13*max(abs(s.constant),abs(s.power),1e-20):
                total+=symmetric_integral(s,stick)
                switches+=int(s.switch() is not None)
                continue
            face=Interface(u,s)
            val,est=quad(lambda x:4*x**3*face.integrand(x**4),0,1,
                         points=[v**.25 for v in face.cuts],epsabs=tol/n**3,
                         epsrel=tol,limit=300)
            total+=val
            error+=est
            switches+=len(face.cuts)
    scale=tau*tau*projection*n/(2*pi)
    return total*scale,error*scale,switches


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--grids',nargs='+',type=int,default=[3,5,7,9,11,15])
    parser.add_argument('--rates',nargs='+',type=float,default=[.25,.5,1.,2.,4.])
    parser.add_argument('--tolerances',nargs='+',type=float,default=[1e-6,1e-9])
    args=parser.parse_args()
    with args.output.open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['n','tau','target','tolerance','scaled_shift_coefficient','quadrature_error_est','switches','repelling_stick_coefficient'])
        for n in args.grids:
            for tau in args.rates:
                for model,weights in [('1+cos',(1,1,0)),('constant',(1,0,0)),('tilted',(1,.3,-.7))]:
                    for tol in args.tolerances:
                        c,e,s=coefficient(n,tau,*weights,tol)
                        sticky=coefficient(n,tau,*weights,tol,stick=True)[0] if n==3 and model=="1+cos" else c
                        writer.writerow([n,tau,model,tol,c,e,s,sticky])
                        f.flush()


if __name__=='__main__':
    main()
