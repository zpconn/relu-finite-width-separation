"""Independent multi-mode characteristic integration and analytic constant-drift tests."""

import argparse
import csv
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

from gaussian_kink import draws, evaluate, geometry, library
from kink_projection import ScalarInterval, face_integral


def zeros(rates, coefs, end):
    keep = np.flatnonzero(coefs)
    rates, coefs = rates[keep], coefs[keep]
    if len(rates) < 2:
        return []
    relative = rates - rates[0]

    def value(t):
        return np.exp(-t * relative) @ coefs

    cuts = [0, *zeros(rates[1:], -relative[1:] * coefs[1:], end), end]
    return [brentq(value, a, b, xtol=2e-13) for a, b in zip(cuts, cuts[1:]) if value(a) * value(b) < 0]


class Interval:
    # Reuse the independently coded scalar solver, whose forward and reverse
    # characteristic paths are adaptive and locate every crossing by root solve.
    step = ScalarInterval.step

    def __init__(self, l, r, lam, sides):
        self.begin, self.end, self.lam, self.sides = l, r, lam, sides

    def displace(self, side, a, b):
        start, end = min(a, b), max(a, b)
        integral = np.exp(-self.lam * start) * (-np.expm1(-(end - start) * self.lam)) / self.lam
        return (1 if b >= a else -1) * float(self.sides[side] @ integral)


def exact_face(n, tau, r, index, arm, tail):
    _, _, lam, proj, arms = geometry(n, tau)
    order = np.argsort(lam)
    lam, proj = lam[order], proj[order]
    mode = proj @ r
    u = mode @ arms[index, arm]
    v = u + mode[:, index] / n
    T = tail / lam.min()
    cuts = sorted({0, T, *zeros(lam, u, T), *zeros(lam, v, T)})
    phases = [Interval(a, b, lam, (u, v)) for a, b in zip(cuts, cuts[1:])]
    defect, err = face_integral(phases, release="right", tol=1e-8)
    return lam, np.ascontiguousarray(u), np.ascontiguousarray(v), defect, err, len(phases) - 1


def discrete_face(fun, lam, u, v, h, tail):
    t = np.r_[np.expm1(np.arange(0, np.log1p(tail / lam.min()), h)), tail / lam.min()]
    table = -np.exp(-t[:-1, None] * lam) * np.expm1(-np.diff(t)[:, None] * lam) / lam
    answer = np.empty(1)
    amb = np.empty(1, dtype=np.int32)
    fun(1, len(lam), len(t) - 1, lam, t, np.ascontiguousarray(table), u, v, 1, answer, amb)
    return answer[0], int(amb[0])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    fun = library(a.library)
    data = []
    for n in (3, 5, 7, 9, 11):
        r = draws(n, 3, 73, "cosine")[0]
        for j, tau in enumerate((0.5, 1.0, 2.0)):
            for case in range(2):
                idx = (2 * j + case) % n
                v = r[j + 2 * case]
                lam, u, w, true, err, cross = exact_face(n, tau, v, idx, case, 40)
                rec = dict(
                    n=n,
                    tau=tau,
                    residual=j + 2 * case,
                    node=idx,
                    orientation=case,
                    zeros=cross,
                    exact=true,
                    quad_error_estimate=err,
                )
                for h, k in ((0.07, "coarse"), (0.035, "medium"), (0.0175, "fine"), (0.00875, "finer")):
                    value, amb = discrete_face(fun, lam, u, w, h, 40)
                    if amb:
                        raise RuntimeError("ambiguous scalar validation sample")
                    rec[k] = value
                data.append(rec)
    with a.output.open("x", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=list(data[0]))
        writer.writeheader()
        writer.writerows(data)
    for k in ("coarse", "medium", "fine", "finer"):
        print(k, max(abs(r[k] - r["exact"]) for r in data))
    if max(abs(r["finer"] - r["exact"]) for r in data) > 1e-5:
        raise ArithmeticError("multi-mode endpoint discrepancy greater than tolerance")
    for n in (3, 5, 7, 9, 11):
        for tau in (0.5, 1.0, 2.0):
            c, b, lam, *_ = geometry(n, tau)
            obs, amb = evaluate(fun, np.ones((1, n)), tau, 0.05, 40, 0)
            np.testing.assert_allclose(obs[0], tau * tau * b / (8 * np.pi * lam[0] ** 2), atol=8e-12)
    print("All 15 constant-target cases passed.")


if __name__ == "__main__":
    main()
