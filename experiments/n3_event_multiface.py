"""Audit the empirical one-face control on mirrored pairs that actually contacted two grid faces."""
import argparse
import csv
import ctypes
import math
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import numpy as np
from n3_event import FIELDS,initial,setup
from boundary_transport_precision import face_model,flux_array,grid_kernel


def bind(library):
    global FLOW
    vec=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
    ints=np.ctypeslib.ndpointer(dtype=np.int32,flags='C_CONTIGUOUS')
    FLOW=ctypes.CDLL(str(library.resolve())).n3_solve_multiface
    FLOW.argtypes=[ctypes.c_int,vec,vec,vec,*([ctypes.c_double]*5),ctypes.c_int,vec,vec,vec,ints,ctypes.c_int]
    FLOW.restype=ctypes.c_int


def restricted_flux(x,m,tau,neurons):
    n=3;_,l0,_=grid_kernel(n,tau);b=(2+tau)/(np.pi**2*l0)
    total=0.
    for i in range(n):
        tangent=np.array([-x[i,1],x[i,0]])
        for aa,wx,wy in neurons:
            a=abs(aa);w=np.array([wx,wy]);side=1 if w@tangent>0 else -1
            phases,reach,_=face_model(n,tau,'1+cos',i,side)
            z=w@x[i]*np.sqrt(m)/(tau*a)
            if abs(z)<reach:total+=a*a*float(flux_array([z],phases)[0])
    return tau*b*n*total/np.sqrt(m)


def run(task):
    m,seed=task;half=initial(m,seed);rows=[]
    for tau in (.5,2.):
        grid,y,p=setup(half,tau);out=np.zeros(len(FIELDS));audit=np.zeros(8);ids=np.full(2048,-1,np.int32)
        for band in (4.,8.,16.,32.):
            code=FLOW(m,half,grid,y,tau,1/32,1e-12,1027.,band,0,out,p,audit,ids,len(ids))
            if code!=7:break
        if code:raise ArithmeticError((code,task,tau))
        k=int(audit[7]);selected=ids[:k];flux=restricted_flux(grid,m,tau,half[selected])
        rows.append(dict(n=3,target='1+cos',m=m,seed=seed,tau=tau,selected_pairs=k,
                         indices=' '.join(str(v) for v in selected),multiface_neurons=int(out[FIELDS.index('multiple_face_neurons')]),
                         origin_hits=int(out[FIELDS.index('origin_hits')]),projected_pair_motion=audit[5],absolute_pair_motion=audit[6],
                         pair_one_face_control=flux,uncontrolled_pair_motion=audit[5]-flux))
    return rows


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--library',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
    p.add_argument('--workers',type=int,default=3);a=p.parse_args()
    with a.output.open('x',newline='') as f,ProcessPoolExecutor(a.workers,initializer=bind,initargs=(a.library,)) as pool:
        writer=None
        for rows in pool.map(run,[(m,s) for m in (8388608,33554432) for s in range(24,36)]):
            if writer is None:writer=csv.DictWriter(f,fieldnames=rows[0]);writer.writeheader()
            writer.writerows(rows);f.flush()
