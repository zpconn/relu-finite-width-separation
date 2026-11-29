"""Matched-family contrast of natural Gaussian slope and mirrored mean shortfalls."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path

from predecessor_path import predecessor_checkout

import numpy as np


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--release',type=Path)
    p.add_argument('--output',type=Path,default=Path('results/initialization-comparison.csv'))
    args=p.parse_args()
    args.release = predecessor_checkout(args.release)
    root=Path(__file__).resolve().parent
    natural=defaultdict(dict)
    for r in read(args.release/'layer-rates/width-runs.csv'):
        x=float(r['X'])
        natural[int(r['n']), int(r['m'])][int(r['seed'])] = (x*x, x*(float(r['c'])*x-float(r['D'])))
    keys=('n','m','seed','tau','target')
    control={tuple(r[k] for k in keys):float(r['scaled_control'])
             for r in read(root/'results/1d/antisymmetric_control.csv')}
    shifts=defaultdict(dict)
    for r in read(root/'results/1d/antisymmetric_runs.csv'):
        if r['target']=='1+cos':
            key=tuple(r[k] for k in keys)
            shifts[int(r['n']),int(r['m']),int(r['seed'])][float(r['tau'])]=float(r['scaled_shift'])-control[key]
    results=[]
    for (n,m),rows in sorted(natural.items()):
        # Widths and estimators reuse every overlapping seed index.
        rng=np.random.default_rng(7757+n)
        common=sorted(s for s in rows if (n,m,s) in shifts)
        extra=sorted(set(rows)-set(common))
        bootcom=rng.choice(common,(4096,len(common)))
        bootextra=rng.choice(extra,(4096,len(extra)))
        boot=np.column_stack([bootcom,bootextra])
        scores=np.array([rows[s] for s in range(len(rows))])
        mirror=np.array([shifts[n,m,s][2]-shifts[n,m,s][.5] for s in common])
        aa=scores[:,1].sum()/scores[:,0].sum()
        mm=mirror.mean()
        replicates=scores[boot,1].sum(axis=1)/scores[boot,0].sum(axis=1)-mirror[bootcom].mean(axis=1)
        scale=np.sqrt(m)
        lo,hi=np.quantile(replicates*scale,[.025,.975])
        results.append(dict(n=n,m=m,natural_seeds=len(rows),mirrored_seeds=len(mirror),
                            natural=aa,mirrored=mm,scaled_difference=(aa-mm)*scale,scaled_lo=lo,scaled_hi=hi))
    with args.output.open('w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=results[0].keys());out.writeheader();out.writerows(results)


if __name__=='__main__':
    main()
