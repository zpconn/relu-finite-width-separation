"""Three-node matched Heun ladder with certified global gate groups and sagitta moments."""
import argparse
import csv
import ctypes
import math
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from boundary_transport_precision import accumulated_grams, static_controls, microscopic_control, expectation

GRIDSHELLS=12
FAMILIES=("1+cos","constant")
STEP_SIZES=(1/64,1/128,1/256)
WIDTHS=(131072,524288,2097152,8388608,33554432)


def setup(library):
    global FLOW
    array=np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
    FLOW=ctypes.CDLL(str(Path(library).resolve())).n3_step
    FLOW.argtypes=[array,ctypes.c_int,array,array,ctypes.c_double,ctypes.c_double,ctypes.c_int,
                   ctypes.c_double,ctypes.c_int,array,ctypes.POINTER(ctypes.c_double)]
    FLOW.restype=ctypes.c_int


def initial(m,seed):
    if m%2 or m<2: raise ValueError("mirror width must be positive and even")
    angle=np.arange(3)*(2*np.pi/3)
    x=np.column_stack((np.cos(angle),np.sin(angle)))
    rng=np.random.default_rng(np.random.SeedSequence([229731,seed,0]))
    return x,rng.standard_normal((m//2,3))


def integrate(x,half,y,tau,step,*,steps=None,tol=1e-10,coordinates=None):
    cap=steps if steps is not None else round(1027/step)
    out=np.empty((2,6+GRIDSHELLS),dtype=float)
    ptr=coordinates.ctypes.data_as(ctypes.POINTER(ctypes.c_double)) if coordinates is not None else None
    count=FLOW(half,len(half),x,y,tau,step,cap,tol,int(steps is not None),out,ptr)
    if count not in (1,2) or not np.isfinite(out[:count]).all():
        raise RuntimeError(f"grouped flow failed with code {count}")
    return out[:count]


def run(task):
    m,seed,steps,targets,tol=task
    x,half=initial(m,seed)
    gs=accumulated_grams(x,half)
    out=[]
    for target in targets:
        y=1+x[:,0] if target=="1+cos" else np.ones(3)
        for tau in (.5,2.):
            b,c1,c2=static_controls(3,tau,y,gs)
            flux=microscopic_control(x,half,tau,target)
            center=expectation(3,m,tau,target)
            for h in steps:
                snapshots=integrate(x,half,y,tau,h,tol=tol)
                for kind,snapshot in zip(("primary","tight"),snapshots):
                    time,rms,Y,*rest=snapshot
                    error=np.array(rest[:3]);shells=rest[3:]
                    radial=math.fsum(shells)
                    # Linear infinite-kernel prediction for the signed remaining
                    # movement. The measured tight-minus-primary is independent.
                    terminal_projection=b*float(error.mean())
                    static_adjusted=np.sqrt(m)*(9*(Y-b*y.mean())-c1-c2)
                    row=dict(n=3,m=m,seed=seed,step=h,target=target,tau=tau,stop=kind,time=time,
                             rms=rms,Y=Y,Z=b*y.mean(),grid_error0=error[0],grid_error1=error[1],
                             grid_error2=error[2],terminal_projection=terminal_projection,
                             linear_control=c1,quadratic_control=c2,flux=flux,finite_center=center,
                             adjusted=static_adjusted-flux+center,radial=radial,tangent=Y-radial)
                    row.update({f'radial_{i}':v for i,v in enumerate(shells)})
                    out.append(row)
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--widths',type=int,nargs='+',default=WIDTHS)
    parser.add_argument('--steps',type=float,nargs='+',default=STEP_SIZES)
    parser.add_argument('--targets',choices=FAMILIES,nargs='+',default=FAMILIES)
    parser.add_argument('--start-seed',type=int,default=24)
    parser.add_argument('--seeds',type=int,default=12)
    parser.add_argument('--workers',type=int,default=3)
    parser.add_argument('--tolerance',type=float,default=1e-10)
    a=parser.parse_args()
    tasks=((m,s,a.steps,a.targets,a.tolerance) for s in range(a.start_seed,a.start_seed+a.seeds) for m in a.widths)
    with a.output.open('x',newline='') as f,ProcessPoolExecutor(a.workers,initializer=setup,initargs=(a.library,)) as pool:
        writer=None
        for rows in pool.map(run,tasks):
            if writer is None:
                writer=csv.DictWriter(f,fieldnames=rows[0]);writer.writeheader()
            writer.writerows(rows);f.flush()


if __name__=='__main__':
    main()
