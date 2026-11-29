"""Independent tests of finite-width centering of the mirrored face control."""
import argparse
import csv
from math import atan, cos, exp, log, pi, sin, sqrt
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.stats import qmc
from scipy.special import ndtri

from boundary_transport_precision import expectation, face_model, flux_array, microscopic_control
from kernel_reference import gram, weight
from kink_projection import constant, endpoint_intervals


def node_data(n, tau, i, direction, constant_target=False):
    theta = 2 * pi * np.arange(n)/n
    kernel = gram(n, tau, "relu")[0]/n
    eig = (kernel.sum(), kernel @ np.cos(theta))
    active = (i + direction*np.arange(1, (n+1)//2)) % n
    cosine = np.zeros(n) if constant_target else np.cos(theta)
    angles = np.cos(theta[active]-theta[i])
    s = (1/n, cosine[i]/n)
    u = (angles.sum()/n, angles @ cosine[active]/n)
    return eig, u, s


def direct_flux(z0, eig, u, s, horizon=300.):
    """Accumulate first and second gate moments directly along the physical clock."""
    left = u
    right = tuple(a+b for a,b in zip(u,s))
    base = float(z0 > 0)
    def val(terms, t):
        return sum(a*exp(-l*t) for a,l in zip(terms,eig))
    def motion(terms, t0, t1):
        return sum(a*(exp(-l*t0)-exp(-l*t1))/l for a,l in zip(terms,eig))

    cuts = {0.,horizon}
    for c,d in (left,right):
        if c*d<0 and eig[1]!=eig[0]:
            switch = log(-d/c)/(eig[1]-eig[0])
            if 0 < switch < horizon:
                cuts.add(switch)
    cuts = sorted(cuts)
    result = 0.
    for sign in (1,-1):
        z = z0
        for a,b in zip(cuts,cuts[1:]):
            if b-a<1e-10:
                continue
            tmid = .5*(a+b)
            vleft, vright = sign*val(left,tmid), sign*val(right,tmid)
            def integral(start,end,side):
                def derivative(t):
                    ambient = val(u,t)
                    kick = val(s,t)
                    g = -ambient/kick if side is None else side
                    return (.5*kick-ambient)*(g-base)-kick*(g*g-base)
                return quad(derivative,start,end,epsabs=2e-13,epsrel=1e-12)[0]

            if z==0 and vleft>0>vright:
                result += integral(a,b,None)
                continue
            side = (z>0) if z else (vright>0)  # right release at a repeller
            v = right if side else left
            end = z + sign*motion(v,a,b)
            if end == 0 or (end>0) == side:
                result += integral(a,b,int(side))
                z = end
                continue
            t = brentq(lambda t: z+sign*motion(v,a,t),a,b,xtol=1e-13)
            result += integral(a,t,int(side))
            if vleft>0>vright:
                z = 0.
                result += integral(t,b,None)
            else:
                other = left if side else right
                z = sign*motion(other,t,b)
                result += integral(t,b,int(not side))
    return result


def endpoint_flux(z,seg):
    sign0 = 1 if z>0 else -1
    baseline = sum(v.displace(int(z>0),v.begin,v.end) for v in seg)
    vals = []
    for branch in (1,-1):
        x = z
        for phase in seg:
            x = phase.step(x,branch)
        vals.append(abs(x))
    return sign0*baseline-(vals[0]-vals[1])/2


def closed_constant(n,tau,m):
    l0 = gram(n,tau,"relu")[0].mean()
    h = tau/(2*n*l0*sqrt(m))
    return constant(n,tau)*atan(h)/h


def gaussian_constant_control(n,tau,m,power=16,scrambles=8):
    """Sample actual Gaussian triples, without changing normal coordinate in the law."""
    l0 = gram(n,tau,"relu")[0].mean()
    theta = 2*np.pi*np.arange(n)/n
    x = np.stack((np.cos(theta),np.sin(theta)))
    L = 1/(n*l0)
    prefactor = sqrt(m)*tau*n*weight(n,tau,"relu")/2
    values = []
    for rep in range(scrambles):
        sampler = qmc.Sobol(3,scramble=True,seed=78497+rep)
        a,wx,wy = ndtri(sampler.random_base2(power)).T
        z = sqrt(m)*(np.stack([wx,wy],axis=1)@x)/(tau*abs(a[:,None]))
        F = np.maximum(L-2*abs(z),0)/4
        values.append(prefactor*np.mean(a*a*F.sum(axis=1)))
    return np.mean(values), np.std(values,ddof=1)/sqrt(scrambles)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path,default=Path("results/boundary_control_check.csv"))
    opts=p.parse_args()
    rows=[]
    mx=0.
    for n in (3,5,9):
        for tau in (.5,2):
            for i in range(n):
                angle=2*pi*i/n
                for side in (-1,1):
                    eig,u,s=node_data(n,tau,i,side)
                    alpha=(cos(angle)+side*np.tan(pi/n)*sin(angle)/n)/4
                    if n==3 and abs(alpha)<1e-14:
                        alpha=0.
                    seg=endpoint_intervals(*eig,s[1]*n,alpha,n)
                    labels = np.array([-.41,-.117,-.032,.024,.161,.57])
                    model, _, _ = face_model(n,tau,"1+cos",i,side)
                    production_values = flux_array(labels,model)
                    for z, production in zip(labels,production_values):
                        expected=direct_flux(z,eig,u,s)
                        actual=endpoint_flux(z,seg)
                        mx=max(mx,abs(expected-actual),abs(expected-production))
    if mx>1e-9:
        raise ArithmeticError(f"pointwise direct gate integral disagreement {mx:g}")
    print(f"408 direct-timewise gate integrals checked, max error {mx:g}.")
    for n in (3,5,9):
        for tau in (.5,2):
            for m in (512,8192):
                prediction=closed_constant(n,tau,m)
                np.testing.assert_allclose(expectation(n,m,tau,"constant"),prediction,atol=1e-11,rtol=0)
                measured,se=gaussian_constant_control(n,tau,m)
                if abs(measured-prediction)>6*se:
                    raise ArithmeticError(f"Gaussian control does not reproduce prediction: {n,tau,m}")
                rows.append((n,tau,m,prediction,measured,se,(measured-prediction)/se))
    # Check the actual orientation, per-neuron weights, sample size and rate factors.
    half=np.random.default_rng(7861).standard_normal((256,3))
    for n in (3,5):
        theta=np.arange(n)*2*pi/n
        x=np.column_stack([np.cos(theta),np.sin(theta)])
        for tau in (.5,2.):
            total=0.
            for i in range(n):
                normal=half[:,1:]@x[i]
                tangential=half[:,1:]@np.array([-x[i,1],x[i,0]])
                labels=sqrt(512)*normal/(tau*np.abs(half[:,0]))
                for side in (-1,1):
                    eig,u,s=node_data(n,tau,i,side)
                    # A conservative bound suffices to avoid many zero-flux integrations.
                    bound=sum((abs(a)+abs(b))/l for a,b,l in zip(u,s,eig))
                    for idx in np.flatnonzero((tangential*side>0)&(abs(labels)<=bound)):
                        total+=half[idx,0]**2*direct_flux(labels[idx],eig,u,s)
            direct=sqrt(512)*tau*weight(n,tau,"relu")*n*total/(2*len(half))
            np.testing.assert_allclose(microscopic_control(x,half,tau,"1+cos"),direct,
                                       atol=2e-10,rtol=0)
    with opts.output.open("x",newline="") as out:
        w=csv.writer(out)
        w.writerow(("n","tau","m","analytic","sobol","sobol_se","difference_in_se"))
        w.writerows(rows)


if __name__=="__main__":
    main()
