"""Short-horizon test of the critical-ratio limit for multiple net gate changes."""
import argparse
import csv
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.stats import t as student

import antisymmetric as solver


def predicted(nratio,tau,time,count):
    lam=(1+tau)/8
    scale=tau*(-np.expm1(-lam*time))/(4*np.pi*lam*np.sqrt(nratio))
    def prob(phi):
        d=scale*np.sin(phi)
        # Stable evaluation of 1+hypot(count-1,d)-hypot(count,d)
        a,b=np.hypot(count-1,d),np.hypot(count,d)
        if d==0: return 0.
        return (d*d/(a+count-1)+d*d/(b+count))/(a+b)
    return (2/np.pi)*quad(prob,0,np.pi/2,epsabs=1e-13)[0]


def cases(lib,n,ratio,seed,step):
    m=ratio*n*n
    theta=np.arange(n)*2*np.pi/n
    x=np.column_stack([np.cos(theta),np.sin(theta)])
    y=1+x[:,0]
    rng=np.random.default_rng(np.random.SeedSequence([229731,seed,0]))
    p0=np.tile(rng.standard_normal((m//2,3)),(2,1))
    p0[m//2:,0]*=-1
    initial=p0[:,1,None]*x[:,0]+p0[:,2,None]*x[:,1]>0
    for tau in (.5,2.):
        params=p0.copy()
        before=0.
        for time in (4.,16.):
            steps=round((time-before)/step)
            assert np.isclose(steps*step,time-before)
            if lib(n,m,params,x,y,tau,step,steps,0.,None)!=steps:
                raise ArithmeticError("short snapshot did not reach requested time")
            before=time
            now=params[:,1,None]*x[:,0]+params[:,2,None]*x[:,1]>0
            changes=np.count_nonzero(initial!=now,axis=1)
            yield dict(n=n,m=m,ratio=ratio,seed=seed,tau=tau,time=time,h=step,
                       any_net=(changes>=1).mean(),multi_net=(changes>=2).mean())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library",type=Path,required=True)
    p.add_argument("--output",type=Path,default=Path("results/threshold-critical-gates.csv"))
    p.add_argument("--summary",type=Path,default=Path("results/threshold-critical-gates-summary.csv"))
    p.add_argument("--step",type=float,default=.0625)
    args=p.parse_args()
    solver.setup(args.library)
    with args.output.open("x",newline="") as out,args.summary.open("x",newline="") as summary:
        raw=aggregate=None
        for n in (5,11,21):
            for ratio in (2,8,32):
                cells={}
                for seed in range(32):
                    for r in cases(solver.FLOW,n,ratio,seed,args.step):
                        if raw is None:
                            raw=csv.DictWriter(out,fieldnames=r)
                            raw.writeheader()
                        raw.writerow(r)
                        cells.setdefault((r["tau"],r["time"]),[]).append(r)
                for (tau,time),rows in cells.items():
                    line=dict(n=n,ratio=ratio,tau=tau,time=time,seeds=len(rows))
                    for metric,count in (("any_net",1),("multi_net",2)):
                        v=np.array([r[metric] for r in rows])
                        half=student.ppf(.975,len(v)-1)*v.std(ddof=1)/np.sqrt(len(v))
                        line.update({metric:v.mean(),metric+"_lo":v.mean()-half,metric+"_hi":v.mean()+half,
                                     metric+"_limit":predicted(ratio,tau,time,count)})
                    if aggregate is None:
                        aggregate=csv.DictWriter(summary,fieldnames=line)
                        aggregate.writeheader()
                    aggregate.writerow(line)
                out.flush()
                summary.flush()


if __name__=="__main__":
    main()
