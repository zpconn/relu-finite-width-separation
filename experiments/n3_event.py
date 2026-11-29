"""Coupled mirrored finite-network midpoint flow with exact within-step contact dynamics."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
import ctypes
from pathlib import Path
import time
import numpy as np

FIELDS=('Y','rms','time','updates','explicit_particles','max_bulk_margin_ratio','face_arrivals','face_departures',
        'origin_hits','origin_departures','repelling_decisions','contact_time','origin_time','distinct_face_neurons',
        'multiple_face_neurons','min_second_projection','deficit0','deficit1','deficit2')


def bind(path):
    global SOLVE
    vec=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
    fn=ctypes.CDLL(str(path.resolve())).n3_solve
    fn.argtypes=[ctypes.c_int,vec,vec,vec,*([ctypes.c_double]*5),ctypes.c_int,vec]
    fn.restype=ctypes.c_int
    SOLVE=fn


def initial(m,seed):
    return np.random.default_rng(np.random.SeedSequence([229731,seed,0])).standard_normal((m//2,3))


def setup(half,tau):
    from boundary_transport_precision import accumulated_grams
    u=np.arange(3)*2*np.pi/3
    grid=np.column_stack([np.cos(u),np.sin(u)])
    stats=accumulated_grams(grid,half)
    gram=sum(B*(a+tau*b) for B,a,b,_,_ in stats)/len(half)
    cross=sum(B*(a+tau*b) for B,_,_,a,b in stats)/len(half)
    return grid,np.ascontiguousarray(1+grid[:,0]),np.linalg.solve(gram,cross)


def run(task):
    m,seed,h,tau,tol,T,release=task
    start=time.monotonic();half=initial(m,seed);grid,y,row=setup(half,tau)
    result=np.zeros(len(FIELDS),dtype=np.float64)
    for cutoff in (4.,8.,16.,32.,64.):
        status=SOLVE(m,half,grid,y,tau,h,tol,T,cutoff,release,result)
        if status!=7:break
    if status:raise ArithmeticError(f'solver status {status}, task {task}')
    d=dict(zip(FIELDS,result))
    scaled=9*np.sqrt(m)
    projection=np.dot(row,result[-3:]); z=row@y
    return dict(n=3,m=m,seed=seed,target='1+cos',tau=tau,step=h,tol=tol,horizon=T,release=release,band=cutoff,
                **d,Z_emp=z,projection=projection,motion_scaled=scaled*(d['Y']-z),
                projected_scaled=scaled*(d['Y']-z+projection),elapsed=time.monotonic()-start)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--library',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--widths',type=int,nargs='+',required=True)
    p.add_argument('--seeds',type=int,nargs='+',required=True)
    p.add_argument('--steps',type=float,nargs='+',default=[.125,.0625])
    p.add_argument('--taus',type=float,nargs='+',default=[.5,2.])
    p.add_argument('--releases',type=int,nargs='+',default=[0],choices=[0,1,2])
    p.add_argument('--tolerance',type=float,default=1e-12)
    p.add_argument('--horizon',type=float,default=1027.)
    p.add_argument('--workers',type=int,default=3)
    a=p.parse_args();tasks=[(m,s,h,tau,a.tolerance,a.horizon,rel) for m in a.widths for s in a.seeds for h in a.steps for tau in a.taus for rel in a.releases]
    with a.output.open('x',newline='') as out, ProcessPoolExecutor(a.workers,initializer=bind,initargs=(a.library,)) as pool:
        wr=None
        for row in pool.map(run,tasks):
            if wr is None:wr=csv.DictWriter(out,fieldnames=list(row));wr.writeheader()
            wr.writerow(row);out.flush()


if __name__=='__main__':main()
