"""Recompute the original 12-family two-width extrapolation from coupled event-aware endpoints."""
import argparse
import csv
import math
from pathlib import Path
import numpy as np
from scipy.stats import t


def records(path):
    with path.open() as f:return list(csv.DictReader(f))


def report(directory,predecessor):
    base={};event={}
    for r in records(predecessor):
        if r['target']=='1+cos' and float(r['step'])==1/64:base[int(r['m']),int(r['seed']),float(r['tau'])]=r
    for filename in ('n3_event_finite.csv','n3_event_holdout.csv'):
        for r in records(directory/filename):
            if float(r['step'])==1/32 and int(r['m']) in [8388608,33554432]:
                event[int(r['m']),int(r['seed']),float(r['tau'])]=r
    def contrast(m,seed):
        raw={};diff={}
        for tau in (.5,2.):
            b=base[m,seed,tau];e=event[m,seed,tau]
            raw[tau]=float(b['adjusted'])
            diff[tau]=9*math.sqrt(m)*(float(e['Y'])+float(e['projection'])-float(b['Y']))
        return np.array([raw[2]-raw[.5],diff[2]-diff[.5]])
    output=[]
    for seed in range(24,36):
        small=contrast(8388608,seed);large=contrast(33554432,seed);prior,correction=2*large-small
        output.append(dict(seed=seed,correction_8m=small[1],correction_32m=large[1],old_intercept=prior,
                           event_correction=correction,event_intercept=prior+correction))
    with (directory/'n3_event_holdout_analysis.csv').open('w',newline='') as out:
        w=csv.DictWriter(out,fieldnames=output[0]);w.writeheader();w.writerows(output)
    for field in ['old_intercept','event_correction','event_intercept']:
        v=np.array([r[field] for r in output]);delta=t.ppf(.975,len(v)-1)*v.std(ddof=1)/np.sqrt(len(v))
        print(f'{field}: {v.mean():.9f} [{v.mean()-delta:.9f}, {v.mean()+delta:.9f}]')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory',type=Path,default=Path('results-next'))
    parser.add_argument('--reference',type=Path,default=Path('results/boundary_transport_precision_holdout.csv'))
    args=parser.parse_args();report(args.directory,args.reference)
