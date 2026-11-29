"""Paired-width integrator diagnostics; centered seed controls cancel from step changes."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.stats import t


def stats(values):
    x=np.asarray(values)
    se=x.std(ddof=1)/np.sqrt(len(x))
    half=t.ppf(.975,len(x)-1)*se
    return [len(x),float(x.mean()),float(se),float(x.mean()-half),float(x.mean()+half)]


def run(folder):
    samples={}
    with (folder/'n3_step_ladder.csv').open() as fp:
        for r in csv.DictReader(fp):
            key=(int(r['m']),int(r['seed']),r['target'],float(r['step']),r['stop'],float(r['tau']))
            if key in samples:raise ValueError(f'duplicate {key}')
            samples[key]=r
    ms=sorted({k[0] for k in samples})
    seeds=sorted({k[1] for k in samples})
    hs=sorted({k[3] for k in samples},reverse=True)
    if len(hs)!=3 or not (hs[0]==2*hs[1]==4*hs[2]):raise ValueError('Requires three step-halving levels.')
    refer={}
    # Historical largest-width endpoints and fresh 131072 baseline.
    for path in [Path('results/boundary_transport_precision_holdout.csv'),
                 Path('results/boundary_transport_precision_holdout_fine.csv'),
                 folder/'n3_step_reference.csv']:
        with path.open() as f:
            for r in csv.DictReader(f):
                k=(int(r['m']),int(r['seed']),r['target'],float(r['step']),'primary',float(r['tau']))
                refer[k]=r
    replay=[]
    for k,r in samples.items():
        if k not in refer:continue
        o=refer[k]
        replay.append(dict(m=k[0],seed=k[1],target=k[2],step=k[3],tau=k[5],
                           mean_diff=float(r['Y'])-float(o['Y']),
                           adjusted_diff=float(r['adjusted'])-float(o['adjusted']),
                           rms_diff=float(r['rms'])-float(o['rms'])))
    with (folder/'n3_step_replay.csv').open('w',newline='') as out:
        wr=csv.DictWriter(out,fieldnames=replay[0]);wr.writeheader();wr.writerows(replay)
    records=defaultdict(dict)
    for m in ms:
        for seed in seeds:
            for target in ['1+cos','constant']:
                for tau in ['paired',.5,2.]:
                    def quantity(step,kind,col):
                        fast=samples[m,seed,target,step,kind,2.]
                        slow=samples[m,seed,target,step,kind,.5]
                        if tau=='paired':return float(fast[col])-float(slow[col])
                        return float((slow if tau==.5 else fast)[col])
                    primary=np.array([quantity(h,'primary','adjusted') for h in hs])
                    tight=np.array([quantity(h,'tight','adjusted') for h in hs])
                    proj=np.array([quantity(h,'tight','terminal_projection') for h in hs])*9*np.sqrt(m)
                    corrected=tight-proj
                    metrics={
                        'coarse':corrected[0],'middle':corrected[1],'fine':corrected[2],
                        'first_increment':corrected[1]-corrected[0],
                        'second_increment':corrected[2]-corrected[1],
                        'fine_minus_coarse':corrected[2]-corrected[0],
                        'first_order_departure':corrected[2]-corrected[1]-.5*(corrected[1]-corrected[0]),
                        'linear_zero_step':2*corrected[2]-corrected[1],
                        'linear_zero_minus_coarse':2*corrected[2]-corrected[1]-corrected[0],
                        'tight_minus_primary_coarse':tight[0]-primary[0],
                        'tight_minus_primary_middle':tight[1]-primary[1],
                        'tight_minus_primary_fine':tight[2]-primary[2],
                        'projection_correction_fine':-proj[2],
                        'fine_radial_coefficient':9*np.sqrt(m)*quantity(hs[-1],'tight','radial')}
                    for metric,v in metrics.items():records[m,target,tau,metric][seed]=v
    # Apply the same paired width extrapolator to each seed at each resolution.
    for (m,target,tau,metric),data in list(records.items()):
        if m!=33554432:continue
        small=records[8388608,target,tau,metric]
        records['8M32M_intercept',target,tau,metric]={s:2*v-small[s] for s,v in data.items()}
    with (folder/'n3_step_summary.csv').open('w',newline='') as out:
        wr=csv.writer(out);wr.writerow(['width','target','tau','metric','n_seeds','mean','se','lo','hi'])
        for key,data in records.items():wr.writerow([*key,*stats(list(data.values()))])
    # Confidence intervals for mean increment ratios reuse whole matched seed
    # families; omit sign-changing denominators and report their frequency.
    rng=np.random.default_rng(672013)
    ix=rng.integers(len(seeds),size=(10000,len(seeds)))
    with (folder/'n3_step_ratios.csv').open('w',newline='') as out:
        wr=csv.writer(out);wr.writerow(['width','target','ratio','nonzero_sign_fraction','lo','hi'])
        for m in [*ms,'8M32M_intercept']:
            for target in ['1+cos','constant']:
                d=np.array([records[m,target,'paired',k][s] for k in ['first_increment','second_increment'] for s in seeds]).reshape(2,-1)
                b=d[:,ix].mean(axis=2)
                used=b[0]*d[0].mean()>0.
                limits=np.quantile(b[1,used]/b[0,used],[.025,.975]) if used.mean()>.975 else ('','')
                wr.writerow([m,target,d[1].mean()/d[0].mean(),used.mean(),*limits])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--folder',type=Path,default=Path('results-next'))
    run(p.parse_args().folder)
