"""Zero-mean initialization control for single-copy antisymmetric endpoints."""
import argparse
import csv
from pathlib import Path

import numpy as np
from antisymmetric import WIDTHS, GRIDS, TAUS, TARGETS, initial_data, references


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--seeds",type=int,default=24)
    args=parser.parse_args()
    with args.output.open("x",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=["n","m","seed","tau","target","scaled_control"])
        writer.writeheader()
        for seed in range(args.seeds):
            for n in GRIDS:
                for m in WIDTHS:
                    x, initial = initial_data(n,m,seed)
                    K0,K1,q0,q1,angles = references(x,initial)
                    for tau in TAUS:
                        row = (np.sin(angles)+(1+tau)*(np.pi-angles)*np.cos(angles))/(2*np.pi)
                        K = np.array([np.roll(row,i) for i in range(n)])
                        b = (2+tau)/(np.pi**2 * row.mean())
                        # Population projection p=(b/N) 1^T is deterministic.
                        defect = q0 + tau*q1 - b*(K0+tau*K1).mean(axis=0)
                        for target in TARGETS:
                            y = np.ones(n) if target=="constant" else 1+x[:,0]
                            control = n*n * (defect @ np.linalg.solve(K,y))
                            writer.writerow(dict(n=n,m=m,seed=seed,tau=tau,target=target,scaled_control=control))


if __name__=="__main__":
    main()
