"""Count ever-flipped neuron/node gates on the same seeds as the mirrored experiments."""

import argparse
import csv
import ctypes
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import product
import math
from pathlib import Path

import numpy as np
import antisymmetric as training
from gaussian_bridge import GRIDS, Solver


@lru_cache
def transports(path):
    return Solver(path)


def run(task):
    path, n, m, seed, h, mirrored = task
    y = 1 + np.cos(2 * np.pi * np.arange(n) / n)
    theta = 2 * np.pi * np.arange(n) / n
    x = np.column_stack((np.cos(theta), np.sin(theta)))
    if mirrored:
        _, initial = training.initial_data(n, m, seed)
    else:
        rng = np.random.default_rng(np.random.SeedSequence([229731, seed, 0]))
        initial = rng.standard_normal((m, 3))
    residual = y - initial[:, 0] @ np.maximum(initial[:, 1:] @ x.T, 0) / np.sqrt(m)
    horizon = math.ceil(2 * np.pi**2 * n * n * np.log(2 * np.sqrt(12) * n**3.5))
    rows = []
    for tau in (0.5, 2.0):
        p = initial.copy()
        metrics = (ctypes.c_longlong * 3)()
        updates = training.FLOW(n, m, p, x, y, tau, h, round(horizon / h), 1e-10, metrics)
        f = p[:, 0] @ np.maximum(p[:, 1:] @ x.T, 0) / np.sqrt(m)
        _, prediction, _ = transports(path).evaluate(residual[None, :], tau, 0.0175, 1)
        rows.append(
            dict(
                n=n,
                m=m,
                seed=seed,
                h=h,
                law="mirrored" if mirrored else "full",
                tau=tau,
                X=residual.mean(),
                updates=updates,
                rms=np.linalg.norm(f - y) / np.sqrt(n),
                contacts=int(metrics[0]),
                inward=int(metrics[1]),
                final_flips=int(metrics[2]),
                scaled_contacts=metrics[0] / np.sqrt(m),
                conditional_contacts=prediction.item(),
            )
        )
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library", required=True, type=Path)
    p.add_argument("--transport-library", required=True, type=Path)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--output", required=True, type=Path)
    a = p.parse_args()
    tasks = [
        (a.transport_library, n, m, s, 0.25, False)
        for n, m, s in product(GRIDS, (131072, 524288), range(24))
    ]
    tasks.extend(
        (a.transport_library, n, 524288, s, 0.0625, mirror)
        for n, s, mirror in product(GRIDS, range(4), (False, True))
    )
    with a.output.open("x", newline="") as f, ProcessPoolExecutor(
        a.workers, initializer=training.setup, initargs=(a.library,)
    ) as pool:
        writer = None
        for rows in pool.map(run, tasks):
            if writer is None:
                writer = csv.DictWriter(f, fieldnames=list(rows[0]))
                writer.writeheader()
            writer.writerows(rows)
            f.flush()


if __name__ == "__main__":
    main()
