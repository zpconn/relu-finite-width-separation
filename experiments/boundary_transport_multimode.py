"""Boundary coefficient for general grid targets with separated one-sided switches."""
import argparse
import csv
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from boundary_transport import Interface, grid_kernel


def zeros(exponents, coefficients):
    """Zeros of a real power sum on (0,1), via recursive derivative isolation."""
    norm=max(abs(coefficients),default=0.)
    mask=abs(coefficients)>4e-14*norm
    a,c=exponents[mask],coefficients[mask]
    if len(a)<=1:return []
    a=a-a[0]
    critical=zeros(a[1:]-a[1],c[1:]*a[1:])
    def evaluate(x):
        return np.dot(c,x**a)
    roots=[]
    cuts=[0.,*critical,1.]
    values=list(map(evaluate,cuts))
    for i,(left,right) in enumerate(zip(cuts,cuts[1:])):
        if values[i]*values[i+1]<0:
            roots.append(brentq(evaluate,left,right,xtol=5e-15))
        elif i>0 and abs(values[i])<1e-14*norm:
            roots.append(left)
    return sorted(set(roots))


class PowerVelocity:
    def __init__(self,powers,weights):
        self.powers=powers
        self.weights=weights

    def add(self,other):
        return PowerVelocity(self.powers,self.weights+other.weights)

    def switches(self):
        return zeros(self.powers,self.weights)

    def __call__(self,z):
        return np.dot(self.weights,z**self.powers)

    def integral(self,lo,hi):
        exponent=self.powers+1.
        return np.dot(self.weights,(hi**exponent-lo**exponent)/exponent)


def multimode(values,tau,tol=1e-8):
    """Returns the scaled single-copy coefficient and quadrature estimate.

    Rejects coincident switches, which can require a rule for a previously
    clamped atom on a repelling face. The first-harmonic solver treats the
    sign-reversing symmetric case analytically.
    """
    y=np.asarray(values,dtype=float)
    n=len(y)
    if n<3 or n%2==0 or tau<=0: raise ValueError("Odd N>=3 and tau>0 required")
    x,lam0,_=grid_kernel(n,tau)
    theta=np.minimum(x,2*np.pi-x)
    row=(np.sin(theta)+(1+tau)*(np.pi-theta)*np.cos(theta))/(2*np.pi)
    eigen=np.fft.rfft(row).real/n
    spectrum=np.fft.rfft(y)
    chosen=np.flatnonzero(abs(spectrum)>2e-14*max(np.max(np.abs(spectrum)),1e-300))
    if len(chosen)==0:return 0.,0.
    denom=np.min(eigen[chosen])
    weights=[]
    exponents=[]
    for k in chosen[np.argsort(eigen[chosen])]:
        part=(spectrum[k]*np.exp(1j*k*x)).real*(1 if k==0 else 2)/n
        power=eigen[k]/denom-1
        if len(exponents) and abs(power-exponents[-1])<1e-13:
            weights[-1]+=part
        else:
            exponents.append(power)
            weights.append(part)
    powers=np.array(exponents)
    weights=np.array(weights)/(n*denom)
    total=error=0.
    for i in range(n):
        s=PowerVelocity(powers,weights[:,i])
        for side in [-1,1]:
            ids=(i+side*np.arange(1,(n+1)//2))%n
            u=PowerVelocity(powers,weights[:,ids]@np.cos(x[ids]-x[i]))
            l,r=u.switches(),u.add(s).switches()
            if any(abs(a-b)<1e-12*max(a,b) for a in l for b in r):
                raise ValueError("Coincident normal velocity switches; specify a repelling-face selection.")
            boundary=Interface(u,s)
            val,err=quad(lambda v:4*v**3*boundary.integrand(v**4),0,1,
                         points=[c**.25 for c in boundary.cuts],limit=300,
                         epsabs=tol/n**3,epsrel=tol)
            total+=val
            error+=err
    scale=tau*tau*(2+tau)*n/(2*np.pi**3*lam0)
    return scale*total,scale*error


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args()
    with args.output.open('w',newline='') as out:
        writer=csv.writer(out)
        writer.writerow(['n','target','tau','tolerance','coefficient','error_est'])
        for n in [5,7,9,11,15]:
            x=np.arange(n)*2*np.pi/n
            y=1+np.cos(x)+.25*np.cos(2*x)-.15*np.sin(2*x)
            for tau in [.5,1.,2.]:
                for tol in [1e-6,1e-9]:
                    c,e=multimode(y,tau,tol)
                    writer.writerow([n,'1+cos+.25cos2-.15sin2',tau,tol,c,e])
