"""Summarize centered layer-control precision, paired step checks and width extrapolation."""
import argparse
import csv
import math
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.stats import t


def analyze(results,paths):
    with (results/'boundary_transport.csv').open() as f:
        model={(int(r['n']),r['target'],r['tau']):float(r['scaled_shift_coefficient'])
               for r in csv.DictReader(f) if float(r['tolerance'])==1e-9}
    groups=defaultdict(dict)
    for path in paths:
        with path.open() as f:
            for r in csv.DictReader(f):
                key=(int(r['n']),int(r['m']),float(r['step']),r['target'],r['tau'])
                s=int(r['seed'])
                if s in groups[key]:raise ValueError(f'duplicate run {key,s}')
                groups[key][s]=np.array([float(r['scaled_static_adjusted']),float(r['adjusted'])])
    for (n,m,h,target,tau),seed_data in list(groups.items()):
        if tau=='2.0':
            groups[n,m,h,target,'paired']={s:y-groups[n,m,h,target,'0.5'][s] for s,y in seed_data.items()}
            model[n,target,'paired']=model[n,target,'2.0']-model[n,target,'0.5']
    def estimate(writer,n,width,h,target,tau,method,ids,obs,pred):
        if len(obs)<2:return
        data=np.stack(obs)
        sd=data.std(axis=0,ddof=1)
        mean=data.mean(axis=0)[1]
        half=t.ppf(.975,len(obs)-1)*sd[1]/np.sqrt(len(obs))
        lo,hi=mean-half,mean+half
        if pred is not None:
            rounded=(format(lo,'.3g')==format(hi,'.3g')==format(pred,'.3g'))
            match=lo<=pred<=hi
        else:
            rounded=match=''
        writer.writerow([n,width,h,target,tau,method,len(obs),min(ids),max(ids),
                         pred,mean,sd[1]/np.sqrt(len(obs)),lo,hi,
                         (sd[0]/sd[1])**2 if sd[1] else '',match,rounded])
    with (results/'boundary_transport_precision_summary.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow(['n','m','step','target','tau','estimator','seeds','min_seed','max_seed',
                                   'prediction','observed','se','lo','hi','variance_gain','model_inside','rounds_to_model_3sf'])
        for (n,m,h,target,tau),data in sorted(groups.items()):
            estimate(w,n,m,h,target,tau,'direct',list(data),list(data.values()),model[n,target,tau])
            # Matched-seed step change. Both controls cancel in the difference.
            if h==.0625 and (n,m,.015625,target,tau) in groups:
                finer=groups[n,m,.015625,target,tau]
                ids=sorted(set(finer)&set(data))
                estimate(w,n,m,h,target,tau,'fine_minus_coarse',ids,
                         [finer[s]-data[s] for s in ids],None)
        for n,h,target,tau in sorted({(n,h,t,q) for n,_,h,t,q in groups}):
            widths=sorted(m for nn,m,hh,t,q in groups if (nn,hh,t,q)==(n,h,target,tau))
            if len(widths)<2:continue
            for k in sorted(set([2,len(widths)])):
                ms=widths[-k:]
                ds=[groups[n,m,h,target,tau] for m in ms]
                ids=sorted(set.intersection(*(set(d) for d in ds)))
                design=np.column_stack((np.ones(len(ms)),1/np.sqrt(ms)))
                fits=np.stack([np.linalg.lstsq(design,np.stack([d[s] for d in ds]),rcond=None)[0] for s in ids])
                for idx,method,pred in [(0,'width_intercept',model[n,target,tau]),(1,'inverse_sqrt_width_term',None)]:
                    estimate(w,n,'+'.join(map(str,ms)),h,target,tau,method,ids,fits[:,idx],pred)
            if len(widths)>=3 and widths[-1]==4*widths[-2]==16*widths[-3]:
                ds=[groups[n,m,h,target,tau] for m in widths[-3:]]
                ids=sorted(set.intersection(*(set(d) for d in ds)))
                estimate(w,n,'+'.join(map(str,widths[-3:])),h,target,tau,'width_curvature',ids,
                         [ds[0][s]-3*ds[1][s]+2*ds[2][s] for s in ids],None)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--results',type=Path,default=Path('results'))
    args=parser.parse_args()
    paths=[args.results/('boundary_transport_precision_'+tag+'.csv') for tag in ['pilot','refined','refined_small']]
    analyze(args.results,paths)
