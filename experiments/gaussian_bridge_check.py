"""Check contact normalization and Fourier projection against independent trajectories."""

import argparse
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar

from gaussian_bridge import GRIDS, Solver, populations
from gaussian_kink import geometry


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library", type=Path, required=True)
    solver = Solver(p.parse_args().library)
    maximum = 0.0
    for n in GRIDS:
        y = 1 + np.cos(2 * np.pi * np.arange(n) / n)
        pop = populations(n, 3, 87)
        full = pop["full"][0]
        dc = pop["constant"][0]
        ac = pop["nonconstant"][0]
        np.testing.assert_allclose(dc + ac - y, full, atol=2e-15)
        np.testing.assert_allclose((ac - y).mean(axis=1), 0, atol=3e-16)
        centered = pop["constant_first"][0] - dc
        fft = np.fft.rfft(centered, axis=1)
        np.testing.assert_allclose(fft[:, 2:], 0, atol=1e-14)
        for tau in (0.5, 2.0):
            c, b, lam, _, _ = geometry(n, tau)
            _, hit, _ = solver.evaluate(np.ones((1, n)), tau, 0.0175, 0)
            analytic = tau / (2 * np.pi * lam[0])
            np.testing.assert_allclose(hit[0], analytic, rtol=5e-13)
            # Independent dense symmetric-matrix evolution; sampled primitives give
            # lower bounds for exact ranges, refined at each sampled local extremum.
            r = full[0]
            angle = 2 * np.pi * np.arange(n) / n
            dot = np.cos(angle[:, None] - angle)
            distance = np.arccos(np.clip(dot, -1, 1))
            K = (np.sin(distance) + (1 + tau) * (np.pi - distance) * dot) / (2 * np.pi * n)
            rates, vectors = np.linalg.eigh(K)
            stop = 32 / rates.min()
            times = np.r_[0.0, np.geomspace(1e-6, stop, 3000)]

            def primitive(ts):
                return (
                    (-np.expm1(-np.asarray(ts)[..., None] * rates) / rates) * (vectors.T @ r)
                ) @ vectors.T

            primitive_table = primitive(times)
            total = 0.0
            for i in range(n):
                for side in (-1, 1):
                    row = np.where(side * np.sin(angle - angle[i]) > 0, dot[i] / n, 0.0)
                    for extra in (0, 1):
                        arm = row.copy()
                        arm[i] += extra / n
                        values = primitive_table @ arm
                        extremes = [values[0], values[-1]]
                        for sign in (-1, 1):
                            v = sign * values
                            indexes = np.nonzero((v[1:-1] < v[:-2]) & (v[1:-1] < v[2:]))[0] + 1
                            for j in indexes:
                                fit = minimize_scalar(
                                    lambda t: sign * (primitive(t) @ arm),
                                    bounds=(times[j - 1], times[j + 1]),
                                    method="bounded",
                                )
                                extremes.append(sign * fit.fun)
                        total += max(extremes) - min(extremes)
            direct = tau * total / (4 * np.pi)
            observed = solver.evaluate(r[None, :], tau, 0.0175, 1)[1].item()
            maximum = max(maximum, abs(direct - observed))
            np.testing.assert_allclose(direct, observed, rtol=1e-9, atol=1e-9)
    print(
        f"15 Fourier projections, 10 analytic contact checks and 10 dense primitive checks passed; largest contact difference {maximum:.3g}"
    )


if __name__ == "__main__":
    main()
