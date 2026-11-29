"""Run the table 5 seed families with gates fixed everywhere on the circle."""
import argparse
import csv
import ctypes
import math
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
COUNTS = {3: 200, 5: 128, 7: 96}
WIDTHS = tuple(512 * 4**j for j in range(6))

def kernel(n, tau):
    t = np.arccos(np.clip(np.cos(np.arange(n)*2*np.pi/n), -1, 1))
    k = (np.sin(t) + (1+tau)*(np.pi-t)*np.cos(t))/(2*np.pi)
    return (2+tau)/(np.pi**2*k.mean())

def bind():
    lib = ctypes.CDLL(str(ROOT/'frozen'/'libfrozen.so'))
    fn = lib.simulate_frozen
    array = np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
    integer,real=ctypes.c_int,ctypes.c_double
    fn.argtypes=[integer,integer,array,array,real,real,integer,real,array]
    fn.restype=None
    return fn

def run(task):
    n,seed,widths,h=task
    fn=bind()
    angle=np.arange(n)*2*np.pi/n
    x=np.column_stack((np.cos(angle),np.sin(angle)))
    rng=np.random.default_rng(np.random.SeedSequence([229731,seed,0]))
    init=rng.standard_normal((max(widths),3))
    horizon=math.ceil(2*math.pi**2*n*n*math.log(2*math.sqrt(12)*n**3.5))
    rows=[]
    for m in widths:
        row=dict(n=n,m=m,seed=seed,h=h,c=n*n*(kernel(n,.5)-kernel(n,2.)))
        for label,tau in [('slow',.5),('fast',2.)]:
            output=np.empty(5)
            fn(n,m,init,x,tau,h,round(horizon/h),1e-11,output)
            row.update(X=output[0])
            for key,value in zip(('mean','rms','steps','mean_live'),output[1:]):
                row[f'{key}_{label}']=value if key!='steps' else int(value)
        row['D']=n*n*(row['mean_slow']-row['mean_fast'])
        row['D_live']=n*n*(row['mean_live_slow']-row['mean_live_fast'])
        if not np.isfinite(list(row.values())).all():
            raise ArithmeticError(task)
        rows.append(row)
    return rows

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--grids',type=int,nargs='+',default=list(COUNTS))
    p.add_argument('--widths',type=int,nargs='+',default=WIDTHS)
    p.add_argument('--workers',type=int,default=2)
    p.add_argument('--seeds',type=int,default=None)
    p.add_argument('--step',type=float,default=.25)
    p.add_argument('--output',type=Path,default=ROOT/'results'/'frozen.csv')
    a=p.parse_args()
    tasks=((n,i,a.widths,a.step) for i in range(max(COUNTS.values()) if a.seeds is None else a.seeds)
           for n in a.grids if a.seeds is not None or i<COUNTS[n])
    with ProcessPoolExecutor(a.workers) as pool,a.output.open('w',newline='') as f:
        writer=None
        for rows in pool.map(run,tasks):
            if writer is None:
                writer=csv.DictWriter(f,fieldnames=rows[0]);writer.writeheader()
            writer.writerows(rows)
            f.flush()

if __name__=='__main__':
    main()
