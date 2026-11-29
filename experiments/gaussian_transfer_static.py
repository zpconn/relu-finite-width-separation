"""High-replication i.i.d. Softplus(2) anchor with exact quadratic recentering."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import numpy as np

from static_activation import design, task_rows
from static_mirror_prefactor import angular_population, rule
from static_ntk import WIDTHS, write_rows
from slope_control import features


def integrated(n, nr, nt, cutoff):
    x,_,cq,copies=design(n,'softplus',2)
    theta,wp,radii,wr=rule(n,nr,nt,cutoff)
    unit=theta @ x.T
    mu,dr=angular_population(radii,'softplus',2,nt*3)
    moments=np.zeros(2)
    for r,pr,zbar,derbar in zip(radii,wr,mu,dr):
        h,dh=features(r*unit,'softplus',2)
        avgh=h.mean(axis=1)
        for j,cp in enumerate(copies):
            bu=(zbar-cp.b*avgh)[:,None]*h @ cp.inv
            bv=(dh*((derbar*theta - cp.b/n*(dh @ x)) @ x.T)) @ cp.inv
            z=h*avgh[:,None]
            uy=h*(h @ cp.v)[:,None]
            vy=dh*(((dh*cp.v) @ x) @ x.T)
            # C_j Q=a² z; single-neuron E[a²]=1, E[a⁴]=3.
            value=np.sum(bu*(z-uy-cp.tau*vy)+cp.tau*bv*(3*z-uy-3*cp.tau*vy),axis=1)
            moments[j]+=pr*(value @ wp)
    return n*n*(moments[1]-moments[0])/(1+cq.mean())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seeds',type=int,default=1024)
    parser.add_argument('--workers',type=int,default=4)
    parser.add_argument('--directory',type=Path,default=Path('results'))
    a=parser.parse_args()
    pref={}
    audited=[]
    for n in (3,5,7):
        mid=integrated(n,64,32,12)
        fine=integrated(n,96,48,14)
        np.testing.assert_allclose(fine,mid,rtol=0,atol=5e-11)
        pref[n]=fine
        audited.append(dict(n=n,static_prefactor=fine,coarse=mid,discrepancy=abs(mid-fine)))
    write_rows(a.directory/'gaussian-static-prefactors.csv',audited)
    tasks=(('softplus',2,s,WIDTHS,(3,5,7),8192) for s in range(a.seeds))
    def adjusted(blocks):
        for rows in blocks:
            for row in rows:
                n,m=row['n'],row['m']
                row['exact_controlled']=(row['controlled_shortfall']-row['diagonal_score']/row['EX2']+pref[n]/m)
                yield row
    with ProcessPoolExecutor(a.workers) as pool:
        write_rows(a.directory/'gaussian-static.csv',adjusted(pool.map(task_rows,tasks,chunksize=1)))


if __name__=='__main__':
    main()
