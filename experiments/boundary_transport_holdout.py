"""Width forecast, matched extrapolation and step check on independent families."""
import argparse
import csv
import math
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.stats import t


def read_groups(paths):
    raw=defaultdict(dict)
    for path in paths:
        with path.open() as f:
            for r in csv.DictReader(f):
                key=(int(r['m']),r['target'],int(r['seed']))
                if r['tau'] in raw[key]:raise ValueError(f'duplicate {key,r["tau"]}')
                raw[key][r['tau']]=float(r['adjusted'])
    data={}
    for (m,target,s),rates in raw.items():
        rates['paired']=rates['2.0']-rates['0.5']
        for rate,z in rates.items():data[m,target,rate,s]=z
    return data


def interval(obs):
    mean=obs.mean()
    n=len(obs)
    variance=obs.var(ddof=1)/n
    return mean,variance,n-1


def difference(x,y):
    xm,vx,nx=interval(x)
    ym,vy,ny=interval(y)
    var=vx+vy
    df=var**2/(vx**2/nx+vy**2/ny)
    return xm-ym,var,df


def analyze(folder):
    train=read_groups([folder/'boundary_transport_precision_refined.csv',folder/'boundary_transport_precision_refined_small.csv'])
    hold=read_groups([folder/'boundary_transport_precision_holdout.csv'])
    fine=read_groups([folder/'boundary_transport_precision_holdout_fine.csv'])
    with (folder/'boundary_transport.csv').open() as f:
        refs={(r['target'],r['tau']):float(r['scaled_shift_coefficient']) for r in csv.DictReader(f)
              if int(r['n'])==3 and float(r['tolerance'])==1e-9}
    ms=np.array([524288,2097152,8388608])
    new=33554432
    basis=np.column_stack((np.ones(3),1/np.sqrt(ms)))
    with (folder/'boundary_transport_holdout_analysis.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=['target','tau','test','observed','se','lo','hi','ref',
                                            'zero_in_difference','rel_margin_pass','approx_seeds_half_width'])
        writer.writeheader()
        for target in ['1+cos','constant']:
            refs[target,'paired']=refs[target,'2.0']-refs[target,'0.5']
            for tau in ['0.5','2.0','paired']:
                pred=refs[target,tau]
                training=np.array([[train[m,target,tau,s] for s in range(24)] for m in ms])
                params=np.linalg.lstsq(basis,training,rcond=None)[0]
                forecast=params[0]+params[1]/np.sqrt(new)
                largest=np.array([hold[new,target,tau,s] for s in range(24,36)])
                small=np.array([hold[ms[-1],target,tau,s] for s in range(24,36)])
                extrapolated=2*largest-small
                refinement=np.array([fine[ms[-1],target,tau,s] for s in range(24,30)])-small[:6]
                for label,stats,ref in [('training_forecast',interval(forecast),None),
                                        ('holdout_direct',interval(largest),pred),
                                        ('holdout_minus_forecast',difference(largest,forecast),0.),
                                        ('holdout_intercept',interval(extrapolated),pred),
                                        ('step_change',interval(refinement),0.)]:
                    value,var,df=stats
                    se=np.sqrt(var)
                    half=t.ppf(.975,df)*se
                    lo,hi=value-half,value+half
                    margin=.0005*abs(pred)
                    seeds=''
                    if label=='holdout_intercept':
                        seeds=max(2,math.ceil((1.96*extrapolated.std(ddof=1)/margin)**2))
                    writer.writerow(dict(target=target,tau=tau,test=label,
                                         observed=value,se=se,lo=lo,hi=hi,ref=ref,
                                         zero_in_difference='' if ref is None else lo<=ref<=hi,
                                         rel_margin_pass='' if ref is None else max(abs(lo-ref),abs(hi-ref))<=margin,
                                         approx_seeds_half_width=seeds))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--results',type=Path,default=Path('results'))
    analyze(parser.parse_args().results)
