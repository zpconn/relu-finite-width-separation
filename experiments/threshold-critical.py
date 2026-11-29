"""Mirrored near-critical sequences with m/N² fixed. Reuses the grouped ReLU solver."""
import argparse
import csv
import math
from pathlib import Path

import numpy as np

import antisymmetric as solver
from kernel_reference import coefficient, gram, weight


def one(n, ratio, seed, step):
    m=ratio*n*n
    if m%2: raise ValueError("mirrored width must be even")
    if n < 3 or n > 21 or n % 2 == 0:
        raise ValueError("Use odd grids up to 21 for the dense bit-mask lookup solver")
    angles=2*np.pi*np.arange(n)/n
    x=np.column_stack([np.cos(angles),np.sin(angles)])
    rng=np.random.default_rng(np.random.SeedSequence([229731,seed,0]))
    draws=rng.standard_normal((m//2,3))
    initial=np.vstack([draws,draws])
    initial[m//2:,0]*=-1
    half=initial[:m//2]
    ref=solver.references(x,initial)
    y=1+x[:,0]
    H=math.ceil(2*np.pi**2*n*n*np.log(2*np.sqrt(12)*n**3.5))
    G0=initial[:,1:]@x.T>0
    row=dict(n=n,m=m,ratio=ratio,seed=seed,step=step,H=H)
    # Geometric tube of unit normal-travel budget, independent of final network.
    mult=(abs(half[:,1:]@x.T)<abs(half[:,:1])/math.sqrt(m)).sum(axis=1)
    row["multi_tube"]=np.mean(mult>=2)
    for tau,label in ((.5,"slow"),(2.,"fast")):
        p=initial.copy()
        updates=solver.FLOW(n,m,p,x,y,tau,step,round(H/step),1e-9,None)
        z=p[:,1,None]*x[:,0]+p[:,2,None]*x[:,1]
        flip=np.count_nonzero((z>0)!=G0,axis=1)
        residual=p[:,0] @ z.clip(0)/math.sqrt(m)-y
        Y=p[:,0] @ np.linalg.norm(p[:,1:],axis=1)/(np.pi*math.sqrt(m))
        kf,kh,qf,qh,_=ref
        b=weight(n,tau,"relu")
        empirical=kf+tau*kh
        rank=np.linalg.matrix_rank(empirical)
        static=(qf+tau*qh)@np.linalg.lstsq(empirical,y,rcond=None)[0]
        row[f"static_rank_{label}"]=rank
        linear=n*n*(qf+tau*qh-b*(kf+tau*kh).mean(axis=0))@np.linalg.solve(gram(n,tau,"relu"),y)
        row.update({f"Y_{label}":Y,f"static_{label}":static,f"linear_{label}":linear,
                    f"rms_{label}":np.linalg.norm(residual)/math.sqrt(n),f"updates_{label}":updates,
                    f"multi_net_{label}":(flip>=2).mean(),f"any_net_{label}":(flip>=1).mean()})
    c=coefficient(n,"relu")
    row["shortfall"]=c-n*n*(row["Y_slow"]-row["Y_fast"])
    row["static"]=c-n*n*(row["static_slow"]-row["static_fast"])
    cv=row["linear_slow"]-row["linear_fast"]
    row["controlled"]=row["shortfall"]+cv
    row["static_controlled"]=row["static"]+cv
    row["dynamic"]=row["shortfall"]-row["static"]
    return row


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library",type=Path,required=True)
    p.add_argument("--grids",type=int,nargs="+",default=[5,7,9,11,15,19,21])
    p.add_argument("--ratios",type=int,nargs="+",default=[2,8,32])
    p.add_argument("--seeds",type=int,default=32)
    p.add_argument("--step",type=float,default=.25)
    p.add_argument("--output",type=Path,default=Path("results/threshold-critical.csv"))
    a=p.parse_args()
    solver.setup(a.library)
    with a.output.open("x",newline="") as out:
        w=None
        for seed in range(a.seeds):
            for n in a.grids:
                for ratio in a.ratios:
                    r=one(n,ratio,seed,a.step)
                    if w is None:
                        w=csv.DictWriter(out,fieldnames=r)
                        w.writeheader()
                    w.writerow(r)
                    out.flush()


if __name__=="__main__":
    main()
