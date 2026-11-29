"""Centered exact quadratic static NTK control for mirrored ReLU pairs."""
import argparse
from functools import lru_cache
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from static_ntk import WIDTHS, geometry, write_rows


@lru_cache(None)
def moment(n, tau):
    """Return E of the order-1/pair_count Taylor coefficient of Z_static."""
    j = (.5,2.).index(tau)
    x, dot, _, _, weights, inverses, _ = geometry(n)
    p, inv = weights[j], inverses[j]
    iy = inv @ (1+x[:,0])
    # On each fixed sector the integrand is a trigonometric polynomial of
    # degree at most four. Recover all coefficients from nine samples of
    # its extension using the same gate mask, then integrate each harmonic.
    freq = np.fft.fftfreq(9,1/9).astype(int)
    angles = np.arange(9)*2*np.pi/9
    bases = np.column_stack((np.cos(angles),np.sin(angles)))
    free = bases @ x.T
    split = (np.arange(n)*2*np.pi/n + np.pi/2)
    edges = np.sort(np.r_[0.,2*np.pi,split % (2*np.pi),(split+np.pi) % (2*np.pi)])
    total = 0.
    for lo,hi in zip(edges[:-1],edges[1:]):
        gates = x @ [np.cos((lo+hi)/2),np.sin((lo+hi)/2)] > 0
        h = free * gates
        v = np.outer(gates,gates) * dot
        u = h[:,:,None]*h[:,None,:]
        bu = (h/np.pi - p @ u) @ inv
        bv = (h/np.pi - p @ v) @ inv
        uy, vy = u @ iy, v @ iy
        # R² has first two moments 2,8.  a² has moments 1,3.
        integrand = -(8*(bu*uy).sum(axis=1) + 2*tau*(bu @ vy + (bv*uy).sum(axis=1))
                      + 3*tau*tau*(bv @ vy))
        primitive = np.full(9,hi-lo,dtype=complex)
        nonzero = freq!=0
        ik = 1j*freq[nonzero]
        primitive[nonzero] = (np.exp(ik*hi)-np.exp(ik*lo))/ik
        total += ((np.fft.fft(integrand)/9) @ primitive).real/(2*np.pi)
    return total


def scores(n,m,ref):
    if m <= 0 or m%2:
        raise ValueError('expected positive even total width')
    k0,k1,q0,q1,_ = ref
    x,cos,cov,_,ps,inverses,_ = geometry(n)
    y = 1 + x[:,0]
    result = {}
    for j,tau in enumerate((.5,2.)):
        p,inv = ps[j],inverses[j]
        k = k0 + tau*k1
        v = q0+tau*q1 - p @ k
        raw = v @ np.linalg.solve(k,y)
        b1 = v @ inv
        first = raw - b1 @ y
        second = -b1 @ (k @ inv @ y - y)
        result[tau] = (raw,first,first - second + 2*moment(n,tau)/m)
    return result


def mirror_static(n,m,ref):
    """Unscaled centered-quadratic Z_static - Z_infinite for each tau."""
    return {k: v[2] for k,v in scores(n,m,ref).items()}


def run(seed_count):
    # Reuse prefixes and all Gaussian draws across grids and widths, as
    # in antisymmetric.initial_data; sufficient statistics use m/2 draws.
    for seed in range(seed_count):
        rng = np.random.default_rng(np.random.SeedSequence([229731,seed,0]))
        acc = {}
        previous = 0
        for m in WIDTHS:
            count = m//2
            for start in range(previous,count,16384):
                theta = rng.standard_normal((min(count-start,16384),3))
                a,w = theta[:,0],theta[:,1:]
                radius=np.linalg.norm(w,axis=1)
                for n in (3,5,7):
                    x,dot = geometry(n)[:2]
                    z=w @ x.T
                    h=z.clip(0)
                    g=(z>0)*a[:,None]
                    new=[h.T @ h,(g.T @ g)*dot,radius @ h/np.pi,
                         (a*a/radius) @ h/np.pi]
                    acc[n] = new if n not in acc else [old+part for old,part in zip(acc[n],new)]
            for n in (3,5,7):
                ref=[v/count for v in acc[n]]+[None]
                for tau,(raw,lin,quad) in scores(n,m,ref).items():
                    yield dict(n=n,m=m,seed=seed,tau=tau,scaled_raw=n*n*raw,
                               scaled_linear_adjusted=n*n*lin,scaled_quadratic_adjusted=n*n*quad,
                               exact_m_prefactor=2*n*n*moment(n,tau))
            previous=count


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--seeds',type=int,default=256)
    p.add_argument('--output',type=Path,default=ROOT/'results/frozen-mirrored-control.csv')
    opts=p.parse_args()
    write_rows(opts.output,run(opts.seeds))
