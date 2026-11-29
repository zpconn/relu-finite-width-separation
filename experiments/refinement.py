"""Phase 1E. Independent-width Gaussian initializations, paired across step sizes."""

import argparse
import csv
import ctypes
import math
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

WIDTHS = (32768, 131072, 524288)
COUNTS = {3: 200, 5: 128}
DENOMINATORS = (4, 8, 16, 32)
SUBSET = 3
ARRAY = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")


def setup(library):
    global simulate
    simulate = ctypes.CDLL(str(library)).relu_flow
    simulate.argtypes = [
        ctypes.c_int,
        ctypes.c_int,
        ARRAY,
        ARRAY,
        ARRAY,
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_int,
        ctypes.c_double,
        ctypes.POINTER(ctypes.c_longlong),
    ]
    simulate.restype = ctypes.c_int


def task_grid(ns, widths, steps, count, first_seed):
    for seed in range(first_seed, max(COUNTS.values()) if count is None else first_seed + count):
        for n in ns:
            if count is None and seed >= COUNTS[n]:
                continue
            for m in widths:
                for denom in steps:
                    if denom != 128 or seed < SUBSET:
                        yield n, m, seed, denom


def run(task):
    n, m, seed, denom = task
    step = 1 / denom
    # Width is an explicit entropy component. Prefixes never recur between widths.
    rng = np.random.default_rng(np.random.SeedSequence([229731, seed, 1, m, 5]))
    initial = rng.standard_normal((m, 3))
    theta = np.arange(n) * (2 * np.pi / n)
    x = np.column_stack((np.cos(theta), np.sin(theta)))
    y = 1 + x[:, 0]
    root_m = math.sqrt(m)

    def endpoint(p):
        z = x @ p[:, 1:].T
        np.maximum(z, 0, out=z)
        f = z @ p[:, 0] / root_m
        q = np.dot(p[:, 0], np.hypot(p[:, 1], p[:, 2])) / (np.pi * root_m)
        return f, q

    f0, q0 = endpoint(initial)
    # At the uniform grid the population projection is constant over grid indices.
    d = np.minimum(theta, 2 * np.pi - theta)

    def weight(tau):
        k = (np.sin(d) + (1 + tau) * (np.pi - d) * np.cos(d)) / (2 * np.pi)
        return ((2 + tau) / np.pi**2) / k.mean()

    horizon = math.ceil(2 * np.pi**2 * n**2 * np.log(2 * np.sqrt(12) * n**3.5))
    row = dict(
        n=n,
        m=m,
        seed=seed,
        step=step,
        H=horizon,
        X=1 - f0.mean(),
        q0=q0,
        c=n**2 * (weight(0.5) - weight(2.0)),
    )
    for label, tau in (("slow", 0.5), ("fast", 2.0)):
        p = initial.copy()
        updates = simulate(n, m, p, x, y, tau, step, horizon * denom, 1e-10, None)
        if not 0 < updates <= horizon * denom:
            raise RuntimeError(f"solver failed at {task}, tau={tau}")
        f, q = endpoint(p)
        rms = np.linalg.norm(f - y) / math.sqrt(n)
        if not np.isfinite([q, rms]).all() or (updates < horizon * denom and rms > 1.01e-10):
            raise RuntimeError(f"bad endpoint for {task}, tau={tau}: {q=}, {rms=}")
        dist = math.sqrt(max(1.0, tau) * (horizon - updates * step) / 2.0) * rms
        row.update(
            {
                f"updates_{label}": updates,
                f"mean_{label}": q,
                f"rms_{label}": rms,
                f"tail_{label}": dist * (np.linalg.norm(p) + dist / 2.0) / (np.pi * root_m),
            }
        )
    row["D"] = n**2 * (row["mean_slow"] - row["mean_fast"])
    return row


def key(row):
    return int(row["n"]), int(row["m"]), int(row["seed"]), round(1 / float(row["step"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--ns", nargs="+", type=int, choices=COUNTS, default=tuple(COUNTS))
    parser.add_argument("--widths", nargs="+", type=int, choices=WIDTHS, default=WIDTHS)
    parser.add_argument(
        "--denominators",
        nargs="+",
        type=int,
        choices=(*DENOMINATORS, 128),
        default=(*DENOMINATORS, 128),
    )
    parser.add_argument(
        "--count", type=int, help="seed count per design, default 200 at N=3 and 128 at N=5"
    )
    parser.add_argument("--first-seed", type=int, default=0)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    if args.first_seed < 0 or (args.count is not None and args.count < 1):
        parser.error("invalid seed range")
    done = set()
    if args.output.exists():
        with args.output.open() as old:
            for row in csv.DictReader(old):
                k = key(row)
                if k in done or not np.isfinite(float(row["D"])):
                    raise ValueError(f"duplicate or invalid existing row {k}")
                done.add(k)
    tasks = task_grid(args.ns, args.widths, args.denominators, args.count, args.first_seed)
    todo = [t for t in tasks if t not in done]
    with (
        ProcessPoolExecutor(
            args.workers, initializer=setup, initargs=(args.library.resolve(),)
        ) as pool,
        args.output.open("a", newline="") as f,
    ):
        writer = None
        for row in pool.map(run, todo, chunksize=1):
            if writer is None:
                writer = csv.DictWriter(f, fieldnames=row)
                if not f.tell():
                    writer.writeheader()
            writer.writerow(row)
            f.flush()


if __name__ == "__main__":
    main()
