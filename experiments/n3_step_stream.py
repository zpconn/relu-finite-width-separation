"""Two-pass, bounded-memory, exact-iid mirrored N=3 Heun and centered controls."""
import argparse
import csv
import ctypes
import os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from time import monotonic

import numpy as np
from boundary_transport_precision import expectation, face_model, flux_array, static_controls
from n3_step import FAMILIES, GRIDSHELLS


def setup(library, reference_sums=False):
    global LIB, REDUCTION_DTYPE
    REDUCTION_DTYPE=np.longdouble if reference_sums else np.float64
    library=ctypes.CDLL(os.fspath(Path(library).resolve()))
    ptr=ctypes.c_void_p
    arr=np.ctypeslib.ndpointer(dtype=np.float64, flags='C_CONTIGUOUS')
    i64=ctypes.c_int64
    real=ctypes.c_double
    specs={'new':([i64,arr,real],ptr),'add':([ptr,arr,i64],ctypes.c_int),
           'fit':([ptr,arr,real,real,ctypes.c_int,real],ctypes.c_int),
           'seal':([ptr,ctypes.POINTER(i64)],ctypes.c_int),'read':([ptr,arr,i64],ctypes.c_int),
           'results':([ptr,arr,i64],ctypes.c_int),'free':([ptr],None)}
    LIB={}
    for key,(args,ret) in specs.items():
        fn=getattr(library,'n3_stream_'+key)
        fn.argtypes=args;fn.restype=ret
        LIB[key]=fn


def checked(code,name):
    if code:raise RuntimeError(f'n3_stream_{name} failed ({code})')


def generator(seed):
    return np.random.default_rng(np.random.SeedSequence([229731,seed,0]))


def stream_chunks(half,chunk):
    # Exactly the 64 contiguous blocks of numpy.array_split used by the released
    # second-order control, independent of the actual stream chunk size.
    blocks=min(64,half)
    base,extra=divmod(half,blocks)
    for block in range(blocks):
        count=base+(block<extra)
        for j in range(0,count,chunk):
            yield block,min(chunk,count-j)


class Controls:
    def __init__(self,m,x,models,dtype=np.float64):
        self.m,self.x=m,x
        self.models=models
        self.gram=x@x.T
        self.normals=np.column_stack((-x[:,1],x[:,0]))
        self.pre={}
        self.flux={key:dtype(0) for key in models}
        self.reach=np.zeros(3)
        for key in models:
            target,tau=key
            for i in range(3):
                for sign in (-1,1):
                    stages,reach,_=face_model(3,tau,target,i,sign)
                    self.pre[key,i,sign]=(stages,reach)
                    self.reach[i]=max(self.reach[i],tau*reach)
        self.blocks=[(0,np.zeros((3,3),dtype),np.zeros((3,3),dtype),np.zeros(3,dtype),np.zeros(3,dtype))
                     for _ in range(min(64,m//2))]

    def update(self,rows,block):
        a=rows[:,0];w=rows[:,1:]
        z=w@self.x.T;h=np.maximum(z,0.)
        gate_a=a[:,None]*(z>0.)
        radius=np.sqrt(np.einsum('ij,ij->i',w,w))
        B,k0,k1,q0,q1=self.blocks[block]
        k0+=h.T@h
        k1+=(gate_a.T@gate_a)*self.gram
        q0+=radius@h/np.pi
        q1+=np.divide(a*a,radius,out=np.zeros_like(a),where=radius>0)@h/np.pi
        self.blocks[block]=(B+len(a),k0,k1,q0,q1)

        root=np.sqrt(self.m)
        abs_a=np.abs(a)
        for i in range(3):
            candidate=np.abs(z[:,i])*root < self.reach[i]*abs_a
            if not np.any(candidate):continue
            scaled=z[candidate,i]*root/abs_a[candidate]
            plus=(w[candidate]@self.normals[i])>0
            weights=a[candidate]**2
            for key in self.models:
                _,tau=key
                labels=scaled/tau
                for sign in (-1,1):
                    segments,reach=self.pre[key,i,sign]
                    use=(plus==(sign==1))&(np.abs(labels)<reach)
                    if use.any():
                        self.flux[key]+=weights[use]@flux_array(labels[use],segments)

    def finish(self,key,y):
        normalized=[(count,k0/count,k1/count,q0/count,q1/count)
                    for count,k0,k1,q0,q1 in self.blocks]
        target,tau=key
        b,c1,c2=static_controls(3,tau,y,normalized)
        microscopic=3*tau*b*self.flux[key]/np.sqrt(self.m)
        return b,c1,c2,microscopic,expectation(3,self.m,tau,target)


def one_seed(task):
    m,seed,h,targets,chunk,tol,offset=task
    steps=(h,) if np.isscalar(h) else tuple(h)
    if m<=0 or m%2 or chunk<1 or not steps or min(steps)<=0 or offset<0:
        raise ValueError('a positive even width, physical step, and chunk size are required')
    angle=np.arange(3)*2*np.pi/3
    x=np.column_stack((np.cos(angle),np.sin(angle)))
    labels={'1+cos':1+x[:,0],'constant':np.ones(3)}
    models=[(target,tau) for target in targets for tau in (.5,2.)]
    fits=[(key,step) for step in steps for key in models]
    start=monotonic();half=m//2
    for threshold in [24.,48.,96.,192.]:
        handle=LIB['new'](half,x,threshold)
        if not handle:raise MemoryError('unable to initialize streaming solver')
        try:
            ctrl=Controls(m,x,models,REDUCTION_DTYPE)
            rng=generator(seed)
            # Normal sampling uses rejection; PCG64.advance cannot skip a known
            # number of Gaussian triples. Save the state after consuming them.
            for j in range(0,offset,chunk):
                rng.standard_normal((min(chunk,offset-j),3))
            start_state=rng.bit_generator.state
            for block,count in stream_chunks(half,chunk):
                rows=rng.standard_normal((count,3))
                checked(LIB['add'](handle,rows,count),'add')
                ctrl.update(rows,block)
            del rows
            final_state=rng.bit_generator.state
            prepared=monotonic()
            certified=True
            for (target,tau),step in fits:
                code=LIB['fit'](handle,labels[target],tau,step,round(1027/step),tol)
                if code==-1:
                    certified=False
                    break
                checked(code,'fit')
            if not certified:continue
            n_near=ctypes.c_int64()
            checked(LIB['seal'](handle,ctypes.byref(n_near)),'seal')
            trained=monotonic()
            rng=generator(seed)
            rng.bit_generator.state=start_state
            for begin in range(0,half,chunk):
                count=min(chunk,half-begin)
                rows=rng.standard_normal((count,3))
                checked(LIB['read'](handle,rows,count),'read')
            if rng.bit_generator.state!=final_state:
                raise RuntimeError('Second pass did not reproduce the initial PCG64 stream')
            endpoints=np.empty((len(fits),6+GRIDSHELLS))
            checked(LIB['results'](handle,endpoints,len(fits)),'results')
            if not np.isfinite(endpoints).all():raise ArithmeticError('nonfinite streaming endpoint')
            data=[]
            constants={key:ctrl.finish(key,labels[key[0]]) for key in models}
            for (key,step),e in zip(fits,endpoints):
                target,tau=key
                time,rms,Y=e[:3]
                b,c1,c2,flux,center=constants[key]
                Z=b*labels[target].mean()
                adjusted=np.sqrt(m)*(9*(Y-Z)-c1-c2)-flux+center
                radial=np.sum(e[6:])
                row=dict(n=3,m=m,seed=seed,step=step,target=target,tau=tau,stop='tight',time=time,
                         rms=rms,Y=Y,Z=Z,grid_error0=e[3],grid_error1=e[4],grid_error2=e[5],
                         terminal_projection=b*e[3:6].mean(),
                         linear_control=c1,quadratic_control=c2,flux=flux,finite_center=center,
                         adjusted=adjusted,radial=radial,tangent=Y-radial)
                row.update({f'radial_{i}':v for i,v in enumerate(e[6:])})
                row.update(near_pairs=n_near.value,cutoff=threshold,offset_pairs=offset)
                data.append(row)
            end=monotonic()
            print(f'm={m} seed={seed} prepare={prepared-start:.2f}s train={trained-prepared:.2f}s '
                  f'replay={end-trained:.2f}s near_pairs={n_near.value}',flush=True)
            return data
        finally:
            LIB['free'](handle)
    raise RuntimeError('The streaming bulk gate certificates failed at every allowed cutoff')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--widths',type=int,nargs='+',required=True)
    parser.add_argument('--step',type=float,required=True)
    parser.add_argument('--targets',choices=FAMILIES,nargs='+',default=['1+cos'])
    parser.add_argument('--offset-pairs',type=int,default=0,help='Initial PCG64 Gaussian triples to skip before the independent half-draw')
    parser.add_argument('--chunk',type=int,default=65536)
    parser.add_argument('--reference-sums',action='store_true',
                        help='Use extended-precision cross-chunk control reductions; pair with the reference native build')
    parser.add_argument('--start-seed',type=int,required=True)
    parser.add_argument('--seeds',type=int,default=1)
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--tolerance',type=float,default=1e-10)
    a=parser.parse_args()
    tasks=((m,s,a.step,a.targets,a.chunk,a.tolerance,a.offset_pairs)
           for s in range(a.start_seed,a.start_seed+a.seeds) for m in a.widths)
    with a.output.open('x',newline='') as f, ProcessPoolExecutor(
            a.workers,initializer=setup,initargs=(a.library,a.reference_sums)) as workers:
        writer=None
        for group in workers.map(one_seed,tasks):
            if writer is None:
                writer=csv.DictWriter(f,fieldnames=group[0]);writer.writeheader()
            writer.writerows(group);f.flush()


if __name__=='__main__':
    main()
