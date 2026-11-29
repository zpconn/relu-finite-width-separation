"""Antisymmetric frozen-gate flow matched to the 1D initial draws and target."""
import argparse
import csv
import math
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

from sweep import ROOT, WIDTHS, bind
sys.path.insert(0, str(ROOT))
from antisymmetric import initial_data, references, endpoint_reference

def run(task):
    n, seed, step = task
    fn = bind()
    horizon = math.ceil(2*np.pi**2*n*n*math.log(2*math.sqrt(12)*n**3.5))
    rows = []
    for m in WIDTHS:
        x, init = initial_data(n, m, seed)
        ref = references(x, init)
        y = 1 + x[:, 0]
        for tau in (.5, 2.):
            out = np.empty(5)
            fn(n, m, init, x, tau, step, round(horizon/step), 1e-11, out)
            z_inf, z_static = endpoint_reference(ref, y, tau)
            if abs(out[0]-1)>1e-11 or not np.isfinite(out).all():
                raise ArithmeticError(f'mirrored initial deficit or endpoint failed for {(n,m,seed,tau)}')
            rows.append(dict(n=n, m=m, seed=seed, tau=tau, h=step, X=out[0],
                             Y_fixed=out[1], Y_live=out[4], Z_static=z_static,
                             Z_infinite=z_inf, rms=out[2], updates=int(out[3])))
    return rows

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--seeds',type=int,default=256)
    p.add_argument('--step',type=float,default=.25)
    p.add_argument('--workers',type=int,default=2)
    p.add_argument('--output',type=Path,default=ROOT/'results/frozen-mirrored.csv')
    args=p.parse_args()
    tasks=((n,i,args.step) for i in range(args.seeds) for n in (3,5,7))
    with ProcessPoolExecutor(args.workers) as pool,args.output.open('w',newline='') as f:
        writer=None
        for rows in pool.map(run,tasks):
            if writer is None:
                writer=csv.DictWriter(f,fieldnames=rows[0])
                writer.writeheader()
            writer.writerows(rows)
            f.flush()

if __name__=='__main__':
    main()
