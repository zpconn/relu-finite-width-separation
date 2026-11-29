"""Generate independent, low-variance static anchor scores for the activation sweep."""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor

import numpy as np

from kernel_reference import ACTIVATIONS, coefficient, gram
from slope_control import control


def task(args):
    activation, param, n, m, seed = args
    theta = np.random.default_rng(np.random.SeedSequence([229731, seed, 0])).standard_normal((m, 3))
    angles = 2*np.pi*np.arange(n)/n
    x = np.column_stack((np.cos(angles), np.sin(angles)))
    deficit, cv, d0 = control(theta, x, activation, param)
    c = coefficient(n, activation, param)
    ex2 = 1 + gram(n, 0, activation, param)[0].mean()
    return *args, deficit, cv, d0, c, ex2, (deficit*(c*deficit-d0)+cv)/ex2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seeds', type=int, default=32)
    parser.add_argument('--workers', type=int, default=4)
    parser.add_argument('--start-seed', type=int, default=0)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    tasks = ((act, par, n, 512*4**j, seed) for seed in range(args.start_seed, args.start_seed+args.seeds)
             for n in (3, 5, 7) for act, par in ACTIVATIONS if act != 'relu' for j in range(6))
    with open(args.output, 'x', newline='') as stream, ProcessPoolExecutor(args.workers) as pool:
        out = csv.writer(stream)
        out.writerow(('activation','param','n','m','seed','X','C','D_static','c','EX2','static_score'))
        for row in pool.map(task, tasks, chunksize=6):
            out.writerow(row)
            stream.flush()


if __name__ == '__main__':
    main()
