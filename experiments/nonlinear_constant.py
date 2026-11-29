"""Exact characteristic flow for the mirrored Gaussian population, constant target.

The width parameter supplies the kick epsilon, independent of quadrature order.
Every endpoint is found by interpolation; no boundary-law coefficient enters.
"""
import argparse
import csv
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import roots_legendre

LD = np.longdouble
PI = np.arccos(LD(-1))


@lru_cache(maxsize=None)
def nodes(order):
    u, w = roots_legendre(order)
    return ((u.astype(LD) + 1) / 2, w.astype(LD) / 2)


def interval(order, lower, upper):
    u, w = nodes(order)
    width = np.asarray(upper - lower, dtype=LD)[..., None]
    return lower[..., None] + u * width, w * width


def theta_rule(order, cutoff):
    # The direction in joint (a,wx,wy) Gaussian coordinates is uniform on S².
    # theta is measured from the |a| axis. The independent squared radius
    # has expectation 3 and factors out of every degree-two population output.
    t = min(PI/8, cutoff)
    edges = np.array([0, t, PI/2-t, PI/2], dtype=LD)
    angle, weights = interval(order, edges[:-1], edges[1:])
    return angle.ravel(), (weights*np.sin(angle)).ravel()


def first_contact(d, p, amplitude):
    # Solve d+p(cosh x−1)−amplitude*sinh x=0 on the descending branch.
    disc = amplitude**2 - d * (2*p-d)
    z = d / (amplitude + np.sqrt(np.maximum(disc, 0)))
    z = np.clip(z, 0, np.nextafter(LD(1),LD(0)))
    return 2*np.arctanh(z)


def coshm1(x):
    return 2*np.sinh(x/2)**2


def evaluate(n, tau, eps, clock, order, polar_rule=theta_rule):
    alpha = PI/(2*n)
    # The sector bisector points along V_g=Q_N(g x); all sectors have equal length.
    v = 1/(2*n*np.sin(alpha))
    st = np.sqrt(LD(tau))
    X = eps*st*v*clock
    theta, wt = polar_rule(order, 8*(1+st)*X)
    r, a = np.sin(theta), np.cos(theta)
    amplitude = st*a
    lo, hi = np.zeros_like(r), np.full_like(r, alpha)
    for _ in range(64):
        midpoint = (lo+hi)/2
        p = r*np.cos(midpoint)
        d = r*np.sin(alpha-midpoint)/np.sin(alpha)
        xmin = np.arctanh(np.minimum(amplitude/p, np.tanh(X)))
        cross = d + p*coshm1(xmin) - amplitude*np.sinh(xmin) < 0
        hi = np.where(cross, midpoint, hi)
        lo = np.where(cross, lo, midpoint)
    # Split each polar slice at the initial angle of first capture.
    phi1, w1 = interval(order, np.zeros_like(r), hi)
    phi2, w2 = interval(order, hi, np.full_like(r, alpha))
    phi = np.concatenate((phi1,phi2),axis=1)
    weights = wt[:,None]*np.concatenate((w1,w2),axis=1)/alpha
    r, a, amplitude = r[:,None], a[:,None], amplitude[:,None]
    p = r*np.cos(phi)
    q = r*np.sin(phi)
    d = r*np.sin(alpha-phi)/np.sin(alpha)
    xmin = np.arctanh(np.minimum(amplitude/p, np.tanh(X)))
    cross = d + p*coshm1(xmin) - amplitude*np.sinh(xmin) < 0
    # Positive branch moves toward the sector center. Negative branch can
    # touch the nearer face, where we keep its tangential solution thereafter.
    dp_plus = p*coshm1(X) + amplitude*np.sinh(X)
    da_plus = a*coshm1(X) + p*np.sinh(X)/st
    hit = np.where(cross, first_contact(d,p,amplitude), X)
    dp_hit = p*coshm1(hit) - amplitude*np.sinh(hit)
    da_hit = -a*coshm1(hit) + p*np.sinh(hit)/st
    a_hit = -a + da_hit
    # On the face, the effective selected node gate is exactly 1/2.
    # Its force V is the original V projected onto the face tangent.
    left = np.where(cross, (X-hit)*np.cos(alpha), LD(0))
    r_hit = q/np.sin(alpha)
    dr_slide = r_hit*coshm1(left) + st*a_hit*np.sinh(left)
    da_slide = a_hit*coshm1(left) + r_hit*np.sinh(left)/st
    # An inward trajectory reaching the hidden origin stays there, with a
    # constant readout and the valid zero subgradient.
    zero = cross & (dr_slide < -r_hit)
    left0 = np.arctanh(np.clip(-r_hit/np.minimum(st*a_hit,-1e-30),0,np.nextafter(LD(1),LD(0))))
    dr_slide = np.where(zero, -r_hit, dr_slide)
    da_slide = np.where(zero, a_hit*coshm1(left0)+r_hit*np.sinh(left0)/st, da_slide)
    dp_minus = dp_hit + dr_slide*np.cos(alpha)
    dq_minus = dr_slide*np.sin(alpha)
    da_minus = da_hit + da_slide
    Rp = np.hypot(p+dp_plus, q)
    Rm = np.hypot(p+dp_minus, q+dq_minus)
    # Form the signed mirror difference using displacements before dividing
    # by eps. This avoids subtracting full order-one neuron outputs.
    odd_radius = ((dp_plus-dp_minus)*(2*p+dp_plus+dp_minus)
                  - dq_minus*(2*q+dq_minus))/(Rp+Rm)
    grid = v*(a*(dp_plus-dp_minus)+da_plus*(p+dp_plus)+da_minus*(p+dp_minus))
    pop = (a*odd_radius+da_plus*Rp+da_minus*Rm)/PI
    scale = 3/(2*eps)
    train = scale*np.sum(weights*grid)
    Y = scale*np.sum(weights*pop)
    K = 3*v*v*np.sum(weights*(p*p+tau*a*a))
    row = 3*v/PI*np.sum(weights*(r*p+tau*a*a*np.cos(phi)))
    return train, Y, row/K, np.sum(weights*cross)/2, np.sum(weights*zero)/2


def run(n,tau,eps,order,polar_rule=theta_rule):
    # eps is explicit; m need not be represented as a floating-point integer.
    e = LD(str(eps))
    def cost(clock):
        if clock == 0:
            return -1.
        return float(evaluate(n,tau,e,LD(clock),order,polar_rule)[0]-1)
    upper=1.
    while cost(upper)<0:
        upper*=2
        if upper>1e4: raise ValueError("interpolation not bracketed")
    U=brentq(cost,0,upper,xtol=5e-15)
    f,Y,Z,contact,zero=evaluate(n,tau,e,LD(U),order,polar_rule)
    # Frozen susceptibility removes any tiny interpolation-clock residual.
    coeff=n*n*(Y-Z*f)/e
    return dict(n=n,tau=tau,epsilon=eps,order=order,clock=U,train=float(f),Y=float(Y),
                Z=float(Z),scaled_shift=float(coeff),captured=float(contact),absorbed=float(zero))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--orders',nargs='+',type=int,default=[12,24,48])
    p.add_argument('--grids',nargs='+',type=int,default=[3,5,7,9,11])
    p.add_argument('--epsilon',nargs='+',type=float,default=[.01,.0025,.000625,.00015625,.0000390625])
    args=p.parse_args()
    with args.output.open('w',newline='') as f:
        writer=None
        for n in args.grids:
            for eps in args.epsilon:
                for order in args.orders:
                    for tau in (.5,2.):
                        row=run(n,tau,eps,order)
                        if writer is None:
                            writer=csv.DictWriter(f,fieldnames=row);writer.writeheader()
                        writer.writerow(row); f.flush()

if __name__=='__main__': main()
