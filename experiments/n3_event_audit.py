"""Post-scaling diagnostic 3. Matched release alternatives, horizon and multiple-face projected flux."""
import argparse
import csv
import ctypes
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import math
import numpy as np
from n3_event import FIELDS,initial,setup


def bind(library):
    global FLOW
    vec=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
    FLOW=ctypes.CDLL(str(library.resolve())).n3_solve_audit
    FLOW.argtypes=[ctypes.c_int,vec,vec,vec,*([ctypes.c_double]*5),ctypes.c_int,vec,vec,vec]
    FLOW.restype=ctypes.c_int


def run(task):
    m,seed=task;half=initial(m,seed);rows=[];h=1/32
    for target in ('1+cos','constant'):
        for tau in (.5,2.):
            grid,y,p=setup(half,tau)
            if target=='constant':y=np.ones(3)
            for selection,stop in ((0,'primary'),(0,'continued'),(1,'primary'),(2,'primary')):
                horizon,tol=(192.,0.) if stop=='continued' else (1027.,1e-12)
                out=np.zeros(len(FIELDS));audit=np.zeros(5)
                for band in (4.,8.,16.,32.,64.):
                    rc=FLOW(m,half,grid,y,tau,h,tol,horizon,band,selection,out,p,audit)
                    if rc!=7:break
                if rc:raise ArithmeticError((rc,task,target,tau,selection,stop))
                d=dict(zip(FIELDS,out));D=d['rms']*np.sqrt(max(1,tau)*(1027-d['time'])/2)
                rows.append(dict(n=3,m=m,seed=seed,target=target,tau=tau,step=h,release=selection,stop=stop,band=band,
                                 **d,projection=p@out[-3:],Z_emp=p@y,scaled_motion=9*np.sqrt(m)*(d['Y']+p@out[-3:]-p@y),
                                 multi_signed=audit[0],multi_absolute=audit[1],origin_signed=audit[2],origin_absolute=audit[3],
                                 parameter_norm_bound=audit[4],continuation_to_H_scaled_bound=9*D*(audit[4]+D/2)/math.pi))
    return rows


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--widths',nargs='+',type=int,default=[524288,8388608,33554432])
    parser.add_argument('--seeds',nargs='+',type=int,default=[24,25])
    parser.add_argument('--workers',type=int,default=3)
    a=parser.parse_args()
    with a.output.open('x',newline='') as f, ProcessPoolExecutor(a.workers,initializer=bind,initargs=(a.library,)) as pool:
        writer=None
        for rows in pool.map(run,[(m,s) for m in a.widths for s in a.seeds]):
            if writer is None:writer=csv.DictWriter(f,fieldnames=rows[0]);writer.writeheader()
            writer.writerows(rows);f.flush()
