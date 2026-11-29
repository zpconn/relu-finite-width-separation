"""Experiment 1B, exact grouped LeakyReLU Heun trajectories."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
import ctypes
import math
from pathlib import Path

import numpy as np
from kernel_reference import coefficient, radial_mean
from slope_control import control

COUNTS = {3: 200, 5: 128, 7: 96}
WIDTHS = (512, 2048, 8192, 32768, 131072, 524288)
GAMMAS = (.1, .25, .5)


def setup(library):
    global FLOW
    FLOW = ctypes.CDLL(str(library.resolve())).leaky_flow
    vec = np.ctypeslib.ndpointer(dtype=np.float64, flags='C_CONTIGUOUS')
    FLOW.argtypes = [ctypes.c_int, ctypes.c_int, vec, vec, vec, ctypes.c_double,
                     ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.c_double]
    FLOW.restype = ctypes.c_int


def features(z, gamma):
    return np.where(z > 0, z, gamma * z)


def observables(p, grid, gamma):
    a, w = p[:, 0], p[:, 1:]
    f = features(w @ grid.T, gamma).T @ a / np.sqrt(len(p))
    q = (1 - gamma) * (a @ np.linalg.norm(w, axis=1)) / (np.pi * np.sqrt(len(p)))
    return f, q


def static_references(p, grid, y, gamma):
    n, m = len(grid), len(p)
    k_a, k_w = np.zeros((n, n)), np.zeros((n, n))
    q_a, q_w, f0 = (np.zeros(n) for _ in range(3))
    q0 = 0.
    for start in range(0, m, 8192):
        block = p[start:start+8192]
        a, w = block[:, 0], block[:, 1:]
        z = w @ grid.T
        s = features(z, gamma)
        g = np.where(z > 0., 1., gamma)
        r = np.linalg.norm(w, axis=1)
        mean, dmean = radial_mean(r, 'leakyrelu', gamma)
        k_a += s.T @ s
        ag = a[:, None] * g
        k_w += ag.T @ ag
        q_a += mean @ s
        q_w += np.divide(dmean*a**2, r, out=np.zeros_like(r), where=r>0) @ (g*z)
        f0 += a @ s
        q0 += a @ mean
    k_w *= grid @ grid.T
    f0 /= np.sqrt(m)
    q0 /= np.sqrt(m)
    static = [q0 + (q_a + tau*q_w) @ np.linalg.solve(k_a + tau*k_w, y-f0) for tau in (.5, 2.)]
    return q0, 1 - f0.mean(), static


def run(task):
    n, m, seed, gamma, step = task
    u = 2 * np.pi * np.arange(n) / n
    grid = np.column_stack((np.cos(u), np.sin(u)))
    y = np.ascontiguousarray(1 + grid[:, 0])
    rng = np.random.default_rng(np.random.SeedSequence([229731, seed, 0]))
    initial = rng.standard_normal((m, 3))
    q0, deficit, static = static_references(initial, grid, y, gamma)
    xcontrol, cv, d_static = control(initial, grid, 'leakyrelu', gamma)
    np.testing.assert_allclose(xcontrol, deficit, rtol=0, atol=1e-11)
    np.testing.assert_allclose(n**2*(static[0]-static[1]), d_static, rtol=0, atol=2e-10)
    horizon = math.ceil(2*np.pi**2*n*n*np.log(2*np.sqrt(12)*n**3.5))
    row = dict(n=n, m=m, seed=seed, activation='leakyrelu', param=gamma, method='heun', step=step,
               growth=0, tol=1e-10, X=deficit, q0=q0, c=coefficient(n, 'leakyrelu', gamma), control=cv)
    for label, tau, z in zip(('slow', 'fast'), (.5, 2.), static):
        p = initial.copy()
        cap = round(horizon/step)
        k = FLOW(n, m, p, grid, y, tau, step, cap, 1e-10, gamma)
        f, q = observables(p, grid, gamma)
        rms = np.sqrt(((f-y)**2).mean())
        row.update({f'static_{label}':z, f'H_{label}':horizon, f'mean_H_{label}':q, f'rms_H_{label}':rms})
        if rms >= 1.001e-10:
            k += FLOW(n, m, p, grid, y, tau, step, 16*cap, 1e-10, gamma)
            f, q = observables(p, grid, gamma)
            rms = np.sqrt(((f-y)**2).mean())
        if not np.isfinite(rms) or rms > 1.001e-10:
            raise ArithmeticError(f'uncertified stopping residual {task} {tau} {rms}')
        row.update({f'mean_{label}':q, f'rms_{label}':rms, f'time_{label}':k*step, f'updates_{label}':k})
    row['D'] = n**2 * (row['mean_slow'] - row['mean_fast'])
    row['D_static'] = n**2 * (static[0] - static[1])
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--library', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--workers', type=int, default=5)
    p.add_argument('--step', type=float, default=.25)
    p.add_argument('--limit-seeds', type=int)
    args = p.parse_args()
    tasks = ((n, m, seed, gamma, args.step) for seed in range(max(COUNTS.values()))
             for n in COUNTS if seed < min(COUNTS[n], args.limit_seeds or COUNTS[n])
             for gamma in GAMMAS for m in WIDTHS)
    with args.output.open('x', newline='') as f, ProcessPoolExecutor(args.workers, initializer=setup, initargs=(args.library,)) as pool:
        writer = None
        for row in pool.map(run, tasks):
            if writer is None:
                writer = csv.DictWriter(f, fieldnames=row)
                writer.writeheader()
            writer.writerow(row)
            f.flush()


if __name__ == '__main__':
    main()
