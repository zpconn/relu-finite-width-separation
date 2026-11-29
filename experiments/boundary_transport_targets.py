"""Additional matched-seed mirrored test of first- and second-harmonic targets."""
import argparse
import csv
import math
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.stats import t
import antisymmetric as solver
from boundary_transport import coefficient
from boundary_transport_multimode import multimode


def target_values(x,target):
    cos,sin=x[:,0],x[:,1]
    if target=='tilted':return 1+.3*cos-.7*sin
    return 1+cos+.25*(cos*cos-sin*sin)-.3*cos*sin


def run(task):
    n,m,seed,step,targets=task
    x,initial=solver.initial_data(n,m,seed)
    k0,k1,q0,q1,theta=solver.references(x,initial)
    horizon=math.ceil(2*np.pi**2*n*n*np.log(2*np.sqrt(12)*n**3.5))
    rows=[]
    for target in targets:
        y=target_values(x,target)
        for tau in [.5,2.]:
            p=initial.copy()
            updates=solver.FLOW(n,m,p,x,y,tau,step,round(horizon/step),1e-10,None)
            a,w=p[:,0],p[:,1:]
            Y=a@np.linalg.norm(w,axis=1)/(np.pi*np.sqrt(m))
            rms=np.linalg.norm(np.maximum(w@x.T,0).T@a/np.sqrt(m)-y)/np.sqrt(n)
            row=(np.sin(theta)+(1+tau)*(np.pi-theta)*np.cos(theta))/(2*np.pi)
            matrix=np.array([np.roll(row,i) for i in range(n)])
            b=(2+tau)/(np.pi**2*row.mean())
            defect=q0+tau*q1-b*(k0+tau*k1).mean(axis=0)
            control=n*n*(defect@np.linalg.solve(matrix,y))
            rows.append(dict(n=n,m=m,seed=seed,target=target,tau=tau,step=step,updates=updates,
                             rms=rms,Y=Y,Z=b*y.mean(),control=control,
                             scaled_coefficient=np.sqrt(m)*(n*n*(Y-b*y.mean())-control)))
    return rows


def summarize(data,output):
    vals=defaultdict(dict)
    with data.open() as f:
        for r in csv.DictReader(f):
            vals[int(r['n']),int(r['m']),r['target'],float(r['tau'])][int(r['seed'])]=float(r['scaled_coefficient'])
    with output.open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['n','m','target','tau','prediction','observed','lo','hi'])
        for key in list(vals):
            n,m,target,rate=key
            if rate!=.5:continue
            x,_=solver.initial_data(n,2,0)
            pred={}
            for rate in [.5,2.]:
                pred[rate]=coefficient(n,rate,1,.3,-.7,1e-9)[0] if target=='tilted' else multimode(target_values(x,target),rate,1e-9)[0]
            vals[n,m,target,'paired']={s:z-vals[n,m,target,.5][s] for s,z in vals[n,m,target,2.].items()}
            pred['paired']=pred[2.]-pred[.5]
            for k,v in pred.items():
                obs=np.array(list(vals[n,m,target,k].values()))
                d=t.ppf(.975,len(obs)-1)*obs.std(ddof=1)/np.sqrt(len(obs))
                writer.writerow([n,m,target,k,v,obs.mean(),obs.mean()-d,obs.mean()+d])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    parser.add_argument('--summary',required=True,type=Path)
    parser.add_argument('--workers',type=int,default=6)
    parser.add_argument('--seeds',type=int,default=24)
    parser.add_argument('--start-seed',type=int,default=0)
    parser.add_argument('--step',type=float,default=.25)
    parser.add_argument('--grids',type=int,nargs='+',default=[5,7,11])
    parser.add_argument('--widths',type=int,nargs='+',default=[32768,131072,524288])
    parser.add_argument('--targets',choices=['tilted','second_harmonic'],nargs='+',default=['tilted','second_harmonic'])
    args=parser.parse_args()
    tasks=((n,m,s,args.step,args.targets) for s in range(args.start_seed,args.start_seed+args.seeds)
           for n in args.grids for m in args.widths)
    with args.output.open('x',newline='') as out,ProcessPoolExecutor(args.workers,initializer=solver.setup,initargs=(args.library,)) as pool:
        writer=None
        for rows in pool.map(run,tasks):
            if writer is None:
                writer=csv.DictWriter(out,fieldnames=rows[0])
                writer.writeheader()
            writer.writerows(rows)
            out.flush()
    summarize(args.output,args.summary)
