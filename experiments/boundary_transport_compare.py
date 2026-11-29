"""Pointwise checks of microscopic predictions against the full mirrored sample."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.stats import t


def compare(results):
    with (results/'boundary_transport.csv').open() as f:
        model={(int(r['n']),float(r['tau']),r['target']):float(r['scaled_shift_coefficient'])
               for r in csv.DictReader(f) if float(r['tolerance'])==1e-9}
    with (results/'1d/antisymmetric_control.csv').open() as f:
        control={(int(r['n']),int(r['m']),int(r['seed']),float(r['tau']),r['target']):
                 float(r['scaled_control']) for r in csv.DictReader(f)}
    runs=defaultdict(dict)
    with (results/'1d/antisymmetric_runs.csv').open() as f:
        for r in csv.DictReader(f):
            n,m,s,tau,target=int(r['n']),int(r['m']),int(r['seed']),float(r['tau']),r['target']
            runs[n,m,tau,target][s]=float(r['scaled_shift'])-control[n,m,s,tau,target]
    for n,m,rate,target in list(runs):
        if rate!=.5: continue
        runs[n,m,'paired',target]={s:v-runs[n,m,.5,target][s] for s,v in runs[n,m,2.,target].items()}
        model[n,'paired',target]=model[n,2.,target]-model[n,.5,target]
    def record(writer,n,width,tau,target,pred,obs):
        mean=obs.mean()
        se=obs.std(ddof=1)/np.sqrt(len(obs))
        h=t.ppf(.975,len(obs)-1)*se
        writer.writerow([n,width,tau,target,pred,len(obs),mean,se,mean-h,mean+h,
                         (mean-pred)/se,abs(mean-pred)<=h])
    series=defaultdict(list)
    with (results/'boundary_transport_compare.csv').open('w',newline='') as out:
        writer=csv.writer(out)
        writer.writerow(['n','width','tau','target','prediction','seeds','observed','se','lo','hi','studentized','covered'])
        for (n,m,tau,target),indexed in runs.items():
            if set(indexed)!=set(range(24)): raise ValueError('Incomplete seed set')
            obs=np.sqrt(m)*np.array([indexed[s] for s in range(24)])
            pred=model[n,tau,target]
            record(writer,n,m,tau,target,pred,obs)
            if m>=32768: series[n,tau,target].append((m,obs))
        for (n,tau,target),trajectory in series.items():
            trajectory.sort(key=lambda item:item[0])
            ms=np.array([m for m,_ in trajectory])
            ys=np.stack([obs for _,obs in trajectory])
            # Conditional on an O(1/m) next term in the unscaled finite-width shift.
            # Apply the identical three-width extrapolation to each seed family.
            fit=np.column_stack((np.ones(len(ms)),1/np.sqrt(ms)))
            intercept=np.linalg.lstsq(fit,ys,rcond=None)[0][0]
            record(writer,n,'three_width_intercept',tau,target,model[n,tau,target],intercept)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--results',type=Path,default=Path('results'))
    compare(parser.parse_args().results)
