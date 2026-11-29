"""Decompose the ReLU regression shift over Gaussian initialization Fourier modes."""

import argparse
import csv
import ctypes
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from pathlib import Path

import numpy as np

from gaussian_kink import draws, evaluate, geometry, library

GRIDS = (3, 5, 7, 9, 11)
LAWS = ("mirrored", "constant", "nonconstant", "constant_first", "full")


class Solver:
    def __init__(self, path):
        self.flow = library(path)
        self.contacts = ctypes.CDLL(str(path.resolve())).first_contacts
        contiguous = np.ctypeslib.ndpointer(np.float64, flags="C_CONTIGUOUS")
        self.contacts.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_double] + [contiguous] * 4
        self.contacts.restype = None

    def evaluate(self, r, tau, h, choice):
        size, n = r.shape
        widths = np.empty((size, n, 2))

        def measure(cases, modes, steps, rates, time, integrals, left, right, release, defects, flags):
            self.contacts(cases, modes, time[-1], rates, left, right, widths)
            self.flow(cases, modes, steps, rates, time, integrals, left, right, release, defects, flags)

        shift, flags = evaluate(measure, r, tau, h, 32, choice)
        contacts = tau / (4 * np.pi) * widths.sum(axis=(1, 2))
        return shift, contacts, flags


def populations(n, exponent, seed):
    full, ex2 = draws(n, exponent, seed, "cosine")
    y = 1 + np.cos(2 * np.pi * np.arange(n) / n)
    noise = full - y
    dc = noise.mean(axis=1, keepdims=True)
    first = noise @ geometry(n, 1.0)[3][1]
    return {
        "mirrored": (y[None, :], 1.0),
        "constant": (y + dc, ex2),
        "nonconstant": (y + noise - dc, 1.0),
        "constant_first": (y + dc + first, ex2),
        "full": (full, ex2),
    }


def task(args):
    path, n, exponent, seed, h, levels = args
    solver = Solver(path)
    laws = populations(n, exponent, seed)
    result = []
    for law, (r, ex2) in laws.items():
        x = r.mean(axis=1)
        s, slow_contacts, flags_s = solver.evaluate(r, 0.5, h, 1)
        f, fast_contacts, flags_f = solver.evaluate(r, 2.0, h, 1)
        d = f - s
        flags = flags_s + flags_f
        # Projected pure constant disorder preserves the mirrored target symmetry.
        # Check how much using permanent pinning changes that counterfactual.
        pinned = d
        if flags.any():
            pinned = (
                evaluate(solver.flow, r, 2.0, h, 32, 0)[0] - evaluate(solver.flow, r, 0.5, h, 32, 0)[0]
            )
        for level in levels:
            use = (
                [0] if law == "mirrored" else np.r_[0 : 2**level, 2**exponent : 2**exponent + 2**level]
            )

            def mean(z):
                return z[use].mean()

            result.append(
                dict(
                    n=n,
                    law=law,
                    level=level,
                    scramble=seed,
                    h=h,
                    ex2=ex2,
                    samples=len(use),
                    slow_weighted=mean(x * s) / ex2,
                    fast_weighted=mean(x * f) / ex2,
                    kappa=mean(x * d) / ex2,
                    unweighted=mean(d),
                    weight_change=mean(x * d) / ex2 - mean(d),
                    slow_contacts=mean(slow_contacts),
                    fast_contacts=mean(fast_contacts),
                    ambiguous_draws=int(np.count_nonzero(flags[use])),
                    pinning_change=mean(x * (pinned - d)) / ex2,
                )
            )
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--grids", type=int, nargs="+", default=GRIDS)
    p.add_argument("--levels", type=int, nargs="+", default=[8, 10, 12])
    p.add_argument("--scrambles", type=int, default=8)
    p.add_argument("--step", type=float, default=0.0175)
    p.add_argument("--workers", type=int, default=6)
    a = p.parse_args()
    tasks = [
        (a.library, n, max(a.levels), seed, a.step, a.levels)
        for seed, n in product(range(a.scrambles), a.grids)
    ]
    with a.output.open("x", newline="") as f, ProcessPoolExecutor(a.workers) as pool:
        writer = None
        for rows in pool.map(task, tasks):
            if writer is None:
                writer = csv.DictWriter(f, fieldnames=list(rows[0]))
                writer.writeheader()
            writer.writerows(rows)
            f.flush()


if __name__ == "__main__":
    main()
