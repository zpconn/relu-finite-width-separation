"""Centered microscopic control and larger-width mirrored endpoint validation."""
import argparse
import csv
import math
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.integrate import quad

import antisymmetric as solver
from boundary_transport import grid_kernel
from kink_projection import endpoint_intervals


def flux_array(labels,segments):
    """Endpoint flux, vectorizing one-sided roots over the initial normal labels."""
    cases=np.asarray(labels,dtype=float)
    left=sum(v.displace(0,v.begin,v.end) for v in segments)
    right=sum(v.displace(1,v.begin,v.end) for v in segments)
    result=np.where(cases>0.,right,-left)
    for branch in (1.,-1.):
        v=cases.copy()
        for phase in segments:
            a,b=phase.begin,phase.end
            dx=np.array([branch*phase.displace(k,a,b) for k in (0,1)])
            side=(v>0).astype(int)
            endpoint=v+dx[side]
            at=v==0.
            # The scalar convention releases right on a repelling face.
            endpoint[at]=dx[1] if dx[0]<0<dx[1] else min(0.,dx[0])+max(0.,dx[1])
            crossed=(~at)&np.where(side==1,endpoint<0.,endpoint>0.)
            if crossed.any():
                if dx[0]>=0>=dx[1]:
                    endpoint[crossed]=0.
                else:
                    # Find the first root of label + displacement on its old side.
                    for k in (0,1):
                        idx=crossed&(side==k)
                        if not idx.any(): continue
                        start=v[idx]
                        lo=np.full(len(start),b); hi=np.full(len(start),a)
                        for _ in range(48):
                            mid=.5*(hi+lo)
                            z=start+branch*phase.displace(k,a,mid)
                            before=(z>=0 if k else z<=0)
                            hi=np.where(before,mid,hi)
                            lo=np.where(before,lo,mid)
                        endpoint[idx]=branch*phase.displace(1-k,.5*(hi+lo),b)
            v=endpoint
        result-=.5*branch*np.abs(v)
    return result


@lru_cache(maxsize=256)
def face_model(n,tau,target,i,direction):
    angles,l0,l1=grid_kernel(n,tau)
    c=np.cos(angles[i]) if target=='1+cos' else 0.
    idx=(i+direction*np.arange(1,(n+1)//2))%n
    alpha=(np.cos(angles[idx]-angles[i])@np.cos(angles[idx])+c/2)/n if target=='1+cos' else 0.
    if n==3 and abs(alpha)<1e-14: alpha=0.
    segments=endpoint_intervals(l0,l1,c,alpha,n)
    reach=sum(max(abs(v.displace(i,v.begin,v.end)) for i in (0,1)) for v in segments)
    cuts={-reach,0.,reach}
    for branch in (1,-1):
        for end in range(1,len(segments)+1):
            for backward in ('left','right'):
                z=0.
                for phase in reversed(segments[:end]):
                    z=phase.step(z,branch,True,backward)
                cuts.add(z)
    return segments,reach,tuple(sorted(cuts))


@lru_cache(maxsize=1000)
def expectation(n,m,tau,target):
    _,l0,_=grid_kernel(n,tau)
    b=(2+tau)/(np.pi**2*l0)
    total=0.
    for i in range(n):
        for direction in (-1,1):
            segments,_,cuts=face_model(n,tau,target,i,direction)
            move=[sum(v.displace(k,v.begin,v.end) for v in segments) for k in (0,1)]
            def integrand(z):
                value=(move[1] if z>0 else -move[0])
                for branch in (1,-1):
                    p=z
                    for phase in segments:
                        p=phase.step(p,branch)
                    value-=.5*branch*abs(p)
                return value/(1+tau*tau*z*z/m)**2
            for a,c in zip(cuts,cuts[1:]):
                if c-a>1e-14:
                    total+=quad(integrand,a,c,epsabs=1e-12,epsrel=1e-10)[0]
    return tau*tau*b*n/(2*np.pi)*total


def microscopic_control(x,half,tau,target):
    n,m=len(x),2*len(half)
    _,l0,_=grid_kernel(n,tau)
    b=(2+tau)/(np.pi**2*l0)
    total=0.
    factor=np.sqrt(m)/tau
    for i in range(n):
        tangent=np.array([-x[i,1],x[i,0]])
        models=[face_model(n,tau,target,i,side) for side in (-1,1)]
        max_reach=max(m[1] for m in models)
        for start in range(0,len(half),65536):
            rows=half[start:start+65536]
            z=rows[:,1:]@x[i]
            a=np.abs(rows[:,0])
            possible=np.abs(z)*factor<max_reach*a
            if not np.any(possible): continue
            labels=z[possible]*factor/a[possible]
            side=(rows[possible,1:]@tangent)>0
            weights=a[possible]**2
            for k,(segments,reach,_) in enumerate(models):
                used=(side==k)&(np.abs(labels)<reach)
                if used.any():
                    total+=weights[used]@flux_array(labels[used],segments)
    return np.sqrt(m)*tau*b*n*total/(2*len(half))


def accumulated_grams(x,half):
    # Equal-weight blocks provide an additional zero-mean off-diagonal control
    # for the second-order static projection. Keep block-level moments separate.
    n=len(x)
    gram=x@x.T
    stats=[]
    blocks=min(64,len(half))
    for values in np.array_split(half,blocks):
        a,w=values[:,0],values[:,1:]
        z=w@x.T
        h=np.maximum(0.,z)
        a_gate=(z>0)*a[:,None]
        radius=np.linalg.norm(w,axis=1)
        B=len(values)
        stats.append((B,h.T@h/B,(a_gate.T@a_gate)*gram/B,
                      radius@h/(np.pi*B),(a*a/radius)@h/(np.pi*B)))
    return stats


def static_controls(n,tau,y,stats):
    theta=np.arange(n)*2*np.pi/n
    t=np.minimum(theta,2*np.pi-theta)
    row=(np.sin(t)+(1+tau)*(np.pi-t)*np.cos(t))/(2*np.pi)
    K=np.array([np.roll(row,i) for i in range(n)])
    inv=np.linalg.inv(K)
    b=(2+tau)/(np.pi**2*row.mean())
    v=inv@y
    samples=sum(x[0] for x in stats)
    defect_sum=np.zeros(n); dev_sum=np.zeros(n)
    diagonal=0.
    for count,k0,k1,q0,q1 in stats:
        k=k0+tau*k1
        weight=count/samples
        defect=weight*(q0+tau*q1-b*k.mean(axis=0))
        dev=weight*((k-K)@v)
        diagonal+=defect@inv@dev
        defect_sum+=defect;dev_sum+=dev
    return b,n*n*(defect_sum@v),-n*n*(defect_sum@inv@dev_sum-diagonal)


def sample(task):
    n,m,seed,step,targets=task
    x,initial=solver.initial_data(n,m,seed)
    half=initial[:m//2]
    stats=accumulated_grams(x,half)
    horizon=math.ceil(2*np.pi**2*n*n*np.log(2*np.sqrt(12)*n**3.5))
    rows=[]
    for target in targets:
        y=np.ones(n) if target=='constant' else 1+x[:,0]
        for tau in [.5,2.]:
            p=initial.copy()
            updates=solver.FLOW(n,m,p,x,y,tau,step,round(horizon/step),1e-10,None)
            pop=train=0.
            for start in range(0,m,65536):
                v=p[start:start+65536]
                pop+=v[:,0]@np.linalg.norm(v[:,1:],axis=1)
                train+=v[:,0]@np.maximum(v[:,1:]@x.T,0.)
            Y=pop/(np.pi*np.sqrt(m))
            rms=np.linalg.norm(train/np.sqrt(m)-y)/np.sqrt(n)
            b,first,second=static_controls(n,tau,y,stats)
            flux=microscopic_control(x,half,tau,target)
            center=expectation(n,m,tau,target)
            static_adjusted=np.sqrt(m)*(n*n*(Y-b)-first-second)
            rows.append(dict(n=n,m=m,seed=seed,step=step,target=target,tau=tau,updates=updates,
                             rms=rms,Y=Y,Z=b,linear_control=first,quadratic_control=second,
                             scaled_static_adjusted=static_adjusted,flux=flux,finite_center=center,
                             adjusted=static_adjusted-flux+center))
    return rows


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--grids',nargs='+',type=int,default=[3,5,7])
    parser.add_argument('--widths',nargs='+',type=int,default=[2097152])
    parser.add_argument('--targets',nargs='+',choices=['1+cos','constant'],default=['1+cos','constant'])
    parser.add_argument('--workers',type=int,default=4)
    parser.add_argument('--seeds',type=int,default=8)
    parser.add_argument('--start-seed',type=int,default=0)
    parser.add_argument('--step',type=float,default=.0625)
    a=parser.parse_args()
    tasks=((n,m,s,a.step,a.targets) for s in range(a.start_seed,a.start_seed+a.seeds) for n in a.grids for m in a.widths)
    with a.output.open('x',newline='') as out,ProcessPoolExecutor(a.workers,initializer=solver.setup,initargs=(a.library,)) as pool:
        writer=None
        for rows in pool.map(sample,tasks):
            if writer is None:
                writer=csv.DictWriter(out,fieldnames=rows[0])
                writer.writeheader()
            writer.writerows(rows)
            out.flush()
