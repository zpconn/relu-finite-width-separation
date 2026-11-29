"""Deterministic mirrored static Taylor coefficients on the smooth activation grid."""
from pathlib import Path
from functools import lru_cache
import numpy as np
from scipy.special import expit, roots_legendre

from static_activation import design
from slope_control import features
from kernel_reference import radial_mean
from static_ntk import write_rows


@lru_cache(None)
def rule(n, nr, nt, cutoff):
    t, wt = roots_legendre(nt)
    v, wv = roots_legendre(nr)
    # All ReLU² kinks are sector boundaries. Smooth cases share this rule.
    edges = np.arange(2*n)*np.pi/n + np.pi/(2*n)
    edges = np.r_[0.,edges,2*np.pi]
    phi=np.concatenate([(lo+hi)/2+(hi-lo)*t/2 for lo,hi in zip(edges[:-1],edges[1:])])
    wp=np.concatenate([(hi-lo)*wt/(4*np.pi) for lo,hi in zip(edges[:-1],edges[1:])])
    r=cutoff*(1+v)/2
    wr=cutoff*wv*r*np.exp(-r*r/2)/2
    return np.stack((np.cos(phi),np.sin(phi)),axis=1),wp,r,wr


def angular_population(r, act, param, order):
    if act!='softplus':
        return radial_mean(r,act,param)
    z,w=roots_legendre(order)
    c=np.cos((z+1)*np.pi/4)
    u=(param*r)[:,None]*c
    val=u/2+np.log1p(np.exp(-u))
    der=(.5-expit(-u))*c
    return (val @ w)/(2*param), der @ w / 2


def prefactors(n,act,param,nr,nt,cutoff):
    x,_,_,copies=design(n,act,param,True)
    theta,wp,radii,wr=rule(n,nr,nt,cutoff)
    unit=theta @ x.T
    mu,dr=angular_population(radii,act,param,nt*3)
    result=np.zeros(2)
    for r,p,zbar,derbar in zip(radii,wr,mu,dr):
        h,dh=features(r*unit,act,param)
        for j,cp in enumerate(copies):
            # q-PK for the readout and hidden pieces before multiplying by a².
            bu=(zbar-cp.b*h.mean(axis=1))[:,None]*h @ cp.inv
            bv=(dh*((derbar*theta - cp.b/n*(dh @ x)) @ x.T)) @ cp.inv
            uy=h*(h @ cp.v)[:,None]
            vy=dh*((((dh*cp.v) @ x)) @ x.T)
            # E[a²]=1, E[a⁴]=3. E[B_j]=0 removes the K centering term.
            value=-np.sum(bu*uy+cp.tau*(bu*vy+bv*uy)+3*cp.tau**2*bv*vy,axis=1)
            result[j]+=p*(value @ wp)
    return 2*n*n*result


def rows():
    for a,b in [('softplus',2),('softplus',5),('gelu',0),('softplus',20),('relu2',0)]:
        for n in (3,5,7):
            coarse=prefactors(n,a,b,48,24,12)
            fine=prefactors(n,a,b,96,48,14)
            finer=prefactors(n,a,b,144,72,16)
            err=max(abs(finer-fine))
            if err>2e-8:
                raise ArithmeticError((a,b,n,coarse,fine,finer))
            yield dict(activation=a,param=b,n=n,scaled_slow=finer[0],scaled_fast=finer[1],
                       paired_shortfall=finer[1]-finer[0],coarse_to_fine=max(abs(fine-coarse)),
                       fine_to_finer=err)


if __name__=='__main__':
    # Cross-check all six ReLU copy coefficients against exact sectorwise Fourier moments.
    from frozen.mirror_control import moment
    for n in (3,5,7):
        np.testing.assert_allclose(prefactors(n,'relu',0,96,48,14),
                                   [2*n*n*moment(n,t) for t in (.5,2.)],rtol=0,atol=1e-12)
    write_rows(Path('results/static-mirror-smooth-prefactors.csv'),rows())
