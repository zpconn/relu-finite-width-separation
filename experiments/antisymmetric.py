"""Experiment 1D. Antisymmetric ReLU Heun flow, single-copy endpoint and gate diagnostics."""
import argparse
import csv
import ctypes
import math
import os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

WIDTHS = (512, 2048, 8192, 32768, 131072, 524288)
GRIDS = (3, 5, 7, 9, 11, 15)
TAUS = (.25, .5, 1., 2., 4.)
TARGETS = ("1+cos", "constant")


def setup(library):
    global FLOW
    array = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
    FLOW = ctypes.CDLL(os.fspath(Path(library).resolve())).relu_flow
    FLOW.argtypes = [ctypes.c_int, ctypes.c_int, array, array, array, ctypes.c_double,
                     ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.POINTER(ctypes.c_longlong)]
    FLOW.restype = ctypes.c_int


def initial_data(n, m, seed):
    if n < 3 or n > 15 or n % 2 == 0 or m <= 0 or m % 2:
        raise ValueError("expected odd grid size in [3,15] and positive even width")
    u = np.arange(n) * 2 * np.pi / n
    x = np.column_stack((np.cos(u), np.sin(u)))
    rng = np.random.default_rng(np.random.SeedSequence([229731, seed, 0]))
    half = rng.standard_normal((m//2, 3))
    params = np.vstack((half, half))
    params[m//2:, 0] *= -1
    return x, params


def references(x, params):
    # Summing over the mirrored pairs reduces the memory required for the Gram.
    n = len(x)
    half = params[:len(params)//2]
    a, w = half[:, 0], half[:, 1:]
    radius = np.linalg.norm(w, axis=1)
    z = x @ w.T
    on = z > 0
    s = np.maximum(z, 0)
    ag = on * a
    dot = x @ x.T
    K0 = (s @ s.T) / len(half)
    K1 = (ag @ ag.T) * dot / len(half)
    q0 = s @ radius / (np.pi * len(half))
    q1 = (on*z) @ (a**2/radius) / (np.pi * len(half))
    t = np.arange(n)*2*np.pi/n
    t = np.minimum(t, 2*np.pi-t)
    return (K0, K1, q0, q1, t)


def endpoint_reference(ref, y, tau):
    K0, K1, q0, q1, t = ref
    matrix = K0 + tau*K1
    weights = np.linalg.solve(matrix, y)
    static = (q0 + tau*q1) @ weights
    row = (np.sin(t) + (1+tau)*(np.pi-t)*np.cos(t))/(2*np.pi)
    infinite = (2+tau) * y.mean() / (np.pi**2 * row.mean())
    return infinite, static


def experiment(task):
    n, m, seed, target, rates, step = task
    x, initial = initial_data(n, m, seed)
    y = np.ones(n) if target == "constant" else 1 + x[:, 0]
    ref = references(x, initial)
    horizon = math.ceil(2*np.pi**2*n*n*np.log(2*np.sqrt(12)*n**3.5))
    rows = []
    for tau in rates:
        params = initial.copy()
        counts = (ctypes.c_longlong*3)()
        updates = FLOW(n, m, params, x, y, tau, step, round(horizon/step), 1e-10, counts)
        a, w = params[:, 0], params[:, 1:]
        z = w @ x.T
        rms = np.linalg.norm(np.maximum(z, 0).T @ a / np.sqrt(m) - y) / np.sqrt(n)
        final_flip = counts[2]
        Y = a @ np.linalg.norm(w, axis=1) / (np.pi*np.sqrt(m))
        infinite, static = endpoint_reference(ref, y, tau)
        d = np.sqrt(max(1.,tau)*max(0.,horizon-step*updates)/2)*rms
        tail = d*(np.linalg.norm(params)+d/2)/(np.pi*np.sqrt(m))
        if not np.isfinite([Y, static, rms, tail]).all() or not 0 <= counts[1] <= counts[0] <= m*n or final_flip > counts[0]:
            raise RuntimeError(f"invalid endpoint for {task} tau={tau}")
        rows.append(dict(n=n, m=m, seed=seed, target=target, step=step, tau=tau, H=horizon,
                         updates=updates, rms=rms, finite_horizon_tail=tail,
                         Y=Y, Z_infinite=infinite, Z_static=static,
                         scaled_shift=n*n*(Y-infinite), scaled_motion=n*n*(Y-static),
                         total_faces=m*n, final_flipped_faces=final_flip,
                         ever_flipped_faces=counts[0], inward_contact_faces=counts[1]))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--seeds", type=int, default=24)
    parser.add_argument("--start-seed", type=int, default=0)
    parser.add_argument("--widths", type=int, nargs="+", default=WIDTHS)
    parser.add_argument("--grids", type=int, nargs="+", default=GRIDS)
    parser.add_argument("--taus", type=float, nargs="+", default=TAUS)
    parser.add_argument("--targets", choices=TARGETS, nargs="+", default=TARGETS)
    parser.add_argument("--step", type=float, default=.25)
    args = parser.parse_args()
    tasks = ((n, m, seed, target, args.taus, args.step)
             for seed in range(args.start_seed,args.start_seed+args.seeds)
             for n in args.grids for m in args.widths for target in args.targets)
    with args.output.open("x", newline="") as out, ProcessPoolExecutor(
        args.workers, initializer=setup, initargs=(args.library,)
    ) as pool:
        writer = None
        for rows in pool.map(experiment, tasks):
            if writer is None:
                writer = csv.DictWriter(out, fieldnames=rows[0])
                writer.writeheader()
            writer.writerows(rows)
            out.flush()


if __name__ == "__main__":
    main()
