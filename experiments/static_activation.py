"""Exact static paired NTK estimator with a diagonal-centered quadratic control."""

import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

import numpy as np

from kernel_reference import ACTIVATIONS, coefficient, gram, radial_mean, weight
from slope_control import features
from static_ntk import WIDTHS, geometry, write_rows


@dataclass
class Copy:
    tau: float
    k: np.ndarray
    inv: np.ndarray
    v: np.ndarray
    b: float


@lru_cache(None)
def design(n, act, param, mirror=False):
    x, cos = geometry(n)[:2]
    y = 1 + x[:, 0]
    cq = np.zeros(n) if mirror else gram(n, 0, act, param).mean(axis=1)
    copies = []
    for tau in (.5, 2.):
        k = gram(n,tau,act,param)
        inv = np.linalg.inv(k)
        copies.append(Copy(tau, k, inv, inv @ (y+cq), weight(n,tau,act,param)))
    return x, cos, cq, copies


def reduce_block(draws, n, act, param, mu, dr, radii, mirror=False):
    x, cos, cq, copies = design(n, act, param, mirror)
    y = 1 + x[:, 0]
    a, w = draws[:,0], draws[:,1:]
    az = w @ x.T
    h, dh = features(az, act, param)
    avgh = h.mean(axis=1)
    avgdw = dh @ x / n
    circle_dw = w * np.divide(dr,radii,out=np.zeros_like(dr),where=radii>0)[:,None]
    ka = h.T @ h
    ad = a[:,None] * dh
    kw = (ad.T @ ad) * cos
    # Cbar Q is all that is needed from the conditional covariance.
    if mirror:
        stats = [ka, kw, np.zeros(n), np.zeros(n), 0.]
    else:
        stats = [ka, kw, ((a*a)*avgh) @ h, a @ h, np.dot(a, mu)]
    for cp in copies:
        # vj = qj - P Kj, evaluated per neuron to preserve cancellations.
        vj = (mu-cp.b*avgh)[:,None]*h
        vj += (cp.tau*a*a)[:,None]*dh*((circle_dw-cp.b*avgdw) @ x.T)
        bj = vj @ cp.inv
        bh = (bj*h).sum(axis=1)
        # B_j [(C_j-C) Q - (K_j-K) K^-1(y+CQ)].
        hpart = -bh * (h @ cp.v) if mirror else bh * (a*a*avgh - h @ cp.v)
        left = (bj*dh) @ x
        right = (dh*cp.v) @ x
        wpart = cp.tau*a*a*np.einsum('ij,ij->i',left,right)
        diag = (hpart-wpart+bj @ y).sum()
        stats.extend([vj.sum(axis=0), diag])
    return stats


def summarize_cell(stats, n, m, seed, act, param, mirror=False):
    x, cos, cq, copies = design(n, act, param, mirror)
    y = 1 + x[:,0]
    independent = m//2 if mirror else m
    ka, kw, cbar, f, q0, vslow, diag_slow, vfast, diag_fast = [z/independent for z in stats]
    f *= np.sqrt(m)
    q0 *= np.sqrt(m)
    deficit = 1 - f.mean()
    paired = []
    for cp,v,diagonal in zip(copies,(vslow,vfast),(diag_slow,diag_fast)):
        k = ka + cp.tau*kw
        eigen_min = np.linalg.eigvalsh(k)[0]
        if eigen_min <= 0:
            raise ArithmeticError(f"Singular Gram at {(n,m,seed,act,param)}")
        drift = np.linalg.solve(k,v)
        linear = v @ cp.inv
        second = linear @ (cbar-cq - (k-cp.k) @ cp.v)
        controlled = (drift @ (y+cbar) - linear @ (y+cq) - second + diagonal/independent)
        raw = q0 + (cp.b/n+drift) @ (y-f)
        first = drift @ (y+cbar) - linear @ (y+cq)
        paired.append(np.array((raw, controlled, first, diagonal/independent)))
    delta = n**2 * (paired[0]-paired[1])
    ex2 = 1 + cq.mean()
    return dict(n=n,m=m,seed=seed,activation=act,param=param,X=deficit,
                D_static=delta[0],Z_slow=paired[0][0],Z_fast=paired[1][0],
                c=coefficient(n,act,param),raw_score=deficit*(coefficient(n,act,param)*deficit-delta[0]),
                first_score=-delta[2],diagonal_score=-delta[3],controlled_score=-delta[1],
                EX2=ex2,controlled_shortfall=-delta[1]/ex2)


def task_rows(task):
    act,param,seed,widths,ns,block,*initialization = task
    mirror = bool(initialization and initialization[0])
    rng = np.random.default_rng(np.random.SeedSequence([229731,seed,0]))
    previous, acc, rows = 0, {}, []
    for m in widths:
        count = m//2 if mirror else m
        for start in range(previous,count,block):
            draws = rng.standard_normal((min(count-start,block),3))
            r = np.hypot(draws[:,1],draws[:,2])
            mu, dr = radial_mean(r,act,param)
            for n in ns:
                vals = reduce_block(draws,n,act,param,mu,dr,r,mirror)
                if n in acc:
                    for i,v in enumerate(vals):
                        acc[n][i] += v
                else:
                    acc[n] = vals
        rows.extend(summarize_cell(acc[n],n,m,seed,act,param,mirror) for n in ns)
        previous = count
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path)
    p.add_argument('--seeds', type=int, default=32)
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--widths', nargs='+', type=int, default=WIDTHS)
    p.add_argument('--grids', nargs='+', type=int, default=(3,5,7))
    p.add_argument('--mirrored-smooth', action='store_true', help='Evaluate the mirrored smooth-activation control with m/2 independent pairs')
    args = p.parse_args()
    tasks = ((act,param,seed,args.widths,args.grids,8192,args.mirrored_smooth) for seed in range(args.seeds)
             for act,param in ACTIVATIONS if act!='relu' and not (args.mirrored_smooth and act=='leakyrelu'))
    with ProcessPoolExecutor(args.workers) as pool:
        default_file = 'static_mirror_smooth.csv' if args.mirrored_smooth else 'static_activation.csv'
        write_rows(args.output or Path('results/1c')/default_file,
                   (row for block in pool.map(task_rows,tasks) for row in block))


if __name__ == '__main__':
    main()
