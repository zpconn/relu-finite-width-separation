"""Conditional iid Gaussian boundary transport under a frozen limiting residual."""

import argparse
import csv
import ctypes
from itertools import product
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.special import ndtri
from scipy.stats import qmc


def library(path):
    fun = ctypes.CDLL(str(path.resolve())).endpoint_defect
    arr = np.ctypeslib.ndpointer(np.float64, flags="C_CONTIGUOUS")
    ints = np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS")
    fun.argtypes = [ctypes.c_int] * 3 + [arr] * 5 + [ctypes.c_int, arr, ints]
    fun.restype = None
    return fun


def geometry(n, tau):
    angle = 2 * np.pi * np.arange(n) / n
    t = np.minimum(angle, 2 * np.pi - angle)
    c = (np.sin(t) + (np.pi - t) * np.cos(t)) / (2 * np.pi)
    k = c + tau * np.cos(t) * (np.pi - t) / (2 * np.pi)
    lam = np.fft.rfft(k).real / n
    b = (2 + tau) / (np.pi**2 * lam[0])
    freq = np.arange(n // 2 + 1)[:, None, None]
    diff = angle[None, :] - angle[:, None]
    projectors = np.cos(freq * diff) / n
    projectors[1:] *= 2
    # Each orientation sees a different active semicircle at face i.
    arms = np.stack([np.cos(diff) * (s * np.sin(diff) > 0) / n for s in (-1, 1)], axis=1)
    return c, b, lam, projectors, arms


def draws(n, log_size, scramble, target):
    theta = 2 * np.pi * np.arange(n) / n
    y = np.ones(n) if target == "constant" else 1 + np.cos(theta)
    if scramble < 0:
        return y[None, :], 1.0
    c = geometry(n, 1.0)[0]
    var = np.fft.rfft(c).real
    # PCA ordering puts the most variable coordinates first in the digital net.
    modes = [np.ones(n) * np.sqrt(var[0] / n)]
    for j in sorted(range(1, len(var)), key=lambda k: -var[k]):
        modes += [np.sqrt(2 * var[j] / n) * f(j * theta) for f in (np.cos, np.sin)]
    u = qmc.Sobol(n, scramble=True, seed=scramble).random_base2(log_size)
    normals = ndtri(u)
    f = normals @ np.stack(modes)
    return np.vstack((y - f, y + f)), 1 + c.mean()


def evaluate(fun, residual, tau, h, tail, choice=0):
    size, n = residual.shape
    _, b, lam, proj, arms = geometry(n, tau)
    order = np.argsort(lam)
    lam, proj = lam[order], proj[order]
    stop = tail / lam.min()
    t = np.expm1(np.arange(0, np.log1p(stop), h))
    t = np.append(t, stop)
    decay = np.exp(-t[:, None] * lam)
    integral = -decay[:-1] * np.expm1(-np.diff(t)[:, None] * lam) / lam
    modes = np.einsum("ki,jli->kjl", residual, proj)
    left = np.einsum("bij,ksj->kbis", arms, modes, optimize=True)
    right = left + modes.transpose(0, 2, 1)[:, :, None, :] / n
    left, right = np.ascontiguousarray(left), np.ascontiguousarray(right)
    shape = size, n, 2
    defects = np.empty(shape)
    ambiguous = np.empty(shape, dtype=np.int32)
    fun(
        size * n * 2,
        len(lam),
        len(t) - 1,
        np.ascontiguousarray(lam),
        t,
        np.ascontiguousarray(integral),
        left,
        right,
        choice,
        defects,
        ambiguous,
    )
    return b * n * tau**2 / (2 * np.pi) * defects.sum(axis=(1, 2)), ambiguous.sum(axis=(1, 2))


def compute(task):
    path, n, log_size, seed, h, tail, target, choice, levels = task
    fun = library(path)
    r, ex2 = draws(n, log_size, seed, target)
    x = r.mean(axis=1)
    terms = {}
    conflicts = np.zeros(len(r), dtype=int)
    for tau, col in ((0.5, "slow"), (1.0, "unit"), (2.0, "fast")):
        coeff, amb = evaluate(fun, r, tau, h, tail, choice)
        terms[col] = x * coeff / ex2
        conflicts += amb
    rows = []
    for level in levels:
        if seed < 0:
            ids = [0]
        else:
            prefix = np.arange(2**level)
            ids = np.r_[prefix, prefix + 2**log_size]
        row = dict(
            n=n,
            target=target,
            law="mirrored" if seed < 0 else "iid",
            log_size=level,
            scramble=seed,
            samples=len(ids),
            h=h,
            tail=tail,
            choice=choice,
        )
        row.update({k: v[ids].mean() for k, v in terms.items()})
        row["conflict_steps"] = conflicts[ids].sum()
        row["kappa"] = row["fast"] - row["slow"]
        row["predicted_shortfall"] = row["kappa"] / np.sqrt(524288)
        rows.append(row)
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--grids", nargs="+", type=int, default=[3, 5, 7, 9, 11])
    p.add_argument("--log-size", type=int, default=7)
    p.add_argument("--repeats", type=int, default=8)
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--h", type=float, default=0.08)
    p.add_argument("--tail", type=float, default=32.0)
    p.add_argument("--target", choices=["constant", "cosine"], default="cosine")
    p.add_argument("--choice", type=int, choices=(-1, 0, 1), default=0)
    p.add_argument("--mirrored", action="store_true")
    p.add_argument("--levels", type=int, nargs="+")
    p.add_argument("--workers", type=int, default=1)
    a = p.parse_args()
    levels = a.levels or [a.log_size]
    if not all(0 <= k <= a.log_size for k in levels):
        p.error("levels must be at most log_size")
    ids = [-1] if a.mirrored else range(a.start, a.start + a.repeats)
    tasks = [
        (a.library, n, a.log_size, s, a.h, a.tail, a.target, a.choice, levels)
        for s, n in product(ids, a.grids)
    ]
    with a.output.open("x", newline="") as f, ProcessPoolExecutor(a.workers) as pool:
        writer = None
        for rows in pool.map(compute, tasks):
            if writer is None:
                writer = csv.DictWriter(f, fieldnames=list(rows[0]))
                writer.writeheader()
            writer.writerows(rows)
            f.flush()


if __name__ == "__main__":
    main()
