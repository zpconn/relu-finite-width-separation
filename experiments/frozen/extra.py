"""Held-out seed block for the small signed frozen shortfall and radial shells."""
import argparse
import csv
import ctypes
import math
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

from sweep import ROOT, WIDTHS, bind
sys.path.insert(0, str(ROOT))
from static_ntk import estimate, geometry, statistics

COUNTS = {3: 1024, 5: 256, 7: 256}

def run(task):
    seed, grids = task
    base = bind()
    fn = ctypes.CDLL(str(ROOT / 'frozen/libfrozen.so')).simulate_frozen_shells
    fn.argtypes = list(base.argtypes) + [base.argtypes[-1]]
    fn.restype = None
    init = np.random.default_rng(np.random.SeedSequence([229731, seed, 0])).standard_normal((WIDTHS[-1], 3))
    rows = []
    for n in grids:
        x = geometry(n)[0]
        horizon = math.ceil(2*math.pi**2*n*n*math.log(2*math.sqrt(12)*n**3.5))
        accum = None
        previous = 0
        for m in WIDTHS:
            for start in range(previous, m, 32768):
                stats = statistics(init[start:min(start+32768, m)], x)
                accum = stats if accum is None else [a+b for a, b in zip(accum, stats)]
            previous = m
            row = estimate(n, m, seed, accum)
            row.update(estimate(n, m, seed, accum, quadratic=True))
            shells_by_rate = []
            for tau, label in [(.5, 'slow'), (2., 'fast')]:
                out, shells = np.empty(5), np.empty(10)
                fn(n, m, init, x, tau, .25, 4*horizon, 1e-11, out, shells)
                np.testing.assert_allclose(row['X'], out[0], atol=1e-10)
                np.testing.assert_allclose(out[4]-out[1], shells.sum(), atol=2e-12)
                row['frozen_'+label],row['rms_'+label],row['updates_'+label],row['live_'+label] = out[1:]
                shells_by_rate.append(shells)
            for i, value in enumerate(n*n*(shells_by_rate[0]-shells_by_rate[1])):
                row[f'shell_{i}'] = value
            rows.append(row)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--start', type=int, default=1024)
    parser.add_argument('--workers', type=int, default=2)
    parser.add_argument('--output', type=Path, default=ROOT/'results/frozen-extra.csv')
    args = parser.parse_args()
    tasks = ((args.start+i, [n for n, count in COUNTS.items() if i<count]) for i in range(max(COUNTS.values())))
    with ProcessPoolExecutor(args.workers) as pool, args.output.open('w', newline='') as f:
        writer = None
        for rows in pool.map(run, tasks):
            if writer is None:
                writer = csv.DictWriter(f, fieldnames=rows[0])
                writer.writeheader()
            writer.writerows(rows)
            f.flush()

if __name__ == '__main__':
    main()
