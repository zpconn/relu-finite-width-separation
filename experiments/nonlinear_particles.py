"""Coupled nonlinear mirrored ReLU population, weighted angular quadrature.

All particle velocities are driven by the current finite-epsilon nonlinear
training output. The fixed initial Gram supplies the time-integration filter
and a matched static readout. The boundary-law coefficient is not an input.
"""
import argparse
import csv
import ctypes
from pathlib import Path

import numpy as np
from nonlinear_constant import LD, PI, nodes

ROOT=Path(__file__).resolve().parent

def quadrature(n,eps,theta_order,band_order,bulk_order,cutoff,band_width):
    # The isotropic joint Gaussian radius factors out by positive homogeneity.
    # Rotation angles resolve both sides of every gate. Angular band and radial
    # cutoff are chosen geometrically, without transport-coefficient inputs.
    lower=np.arctan(cutoff*eps)
    # Integrate the narrow Gaussian polar cap above the explicit exclusion
    # and a separate broad domain in the original polar measure.
    theta_cuts=np.unique(np.clip([lower,4*lower,np.sqrt(eps),.05,.4,PI/2],lower,PI/2))
    tv,tw=nodes(theta_order)
    th=(theta_cuts[:-1,None]+np.diff(theta_cuts)[:,None]*tv).ravel()
    wt=(np.diff(theta_cuts)[:,None]*tw).ravel()*np.sin(th)
    r,a=np.sin(th),np.cos(th)
    band=np.minimum(PI/(2*n),band_width*eps*(a/r+eps))
    # The 2N boundary angles on an odd grid are pi/2 + j*pi/N. The interior
    # panels use Gauss nodes. Band panels may be refined independently.
    origin=PI/2+np.arange(2*n,dtype=LD)*PI/n
    def shell(lo,hi,order):
        v,w=nodes(order)
        angle=origin[:,None,None]+lo[None,:,None]+(hi-lo)[None,:,None]*v
        weight=(hi-lo)[None,:,None]*wt[None,:,None]*w/(2*PI)
        As=np.broadcast_to(a[None,:,None],angle.shape)
        Rs=np.broadcast_to(r[None,:,None],angle.shape)
        return (np.column_stack([As.ravel(),(Rs*np.cos(angle)).ravel(),(Rs*np.sin(angle)).ravel()]),
                np.broadcast_to(weight,angle.shape).ravel().copy())
    # Near-face widths primarily scale as eps*a/r. Split the band itself at
    # several fractions so many intervals cover the moving capture thresholds.
    splits=[0.,.0625,.125,.25,.5,1.]
    pieces=[shell(band*j,band*k,band_order) for j,k in zip(splits,splits[1:])]
    pieces.append(shell(band,PI/n-band,bulk_order))
    pieces += [shell(PI/n-band*k,PI/n-band*j,band_order) for j,k in zip(splits,splits[1:])]
    plus=np.concatenate([p for p,w in pieces])
    weights=np.concatenate([w for p,w in pieces])
    # Condition on retained mass, and use exactly the same normalized weights
    # for the nonlinear and static predictions.
    weights/=weights.sum()
    return plus,weights,float(1-np.cos(lower))


def bind(path):
    lib=ctypes.CDLL(str(path.resolve()))
    fn=lib.particles_step
    array=np.ctypeslib.ndpointer(dtype=np.longdouble,flags='C_CONTIGUOUS')
    ints=np.ctypeslib.ndpointer(dtype=np.int32,flags='C_CONTIGUOUS')
    fn.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.c_longdouble,ctypes.c_longdouble,
                 ctypes.c_longdouble,array,array,array,ints]
    fn.restype=ctypes.c_int
    return fn


def endpoint(n,tau,eps,theta_order,band_order,bulk_order,cutoff,band_width,step,growth,target,fn):
    eps=LD(str(eps))
    plus,weight,excluded=quadrature(n,eps,theta_order,band_order,bulk_order,cutoff,band_width)
    particles=np.ascontiguousarray(np.concatenate((plus,plus)),dtype=LD)
    p=len(plus)
    particles[p:,0]*=-1
    faces=np.full(len(particles),-1,dtype=np.int32)
    angles=np.arange(n,dtype=LD)*2*PI/n
    grid=np.column_stack((np.cos(angles),np.sin(angles)))
    y=np.ones(n,dtype=LD)
    if target=='cos': y+=grid[:,0]
    proj0=plus[:,1]*grid[:,None,0]+plus[:,2]*grid[:,None,1]
    gate=proj0>0
    relu=np.maximum(proj0,0)
    a=plus[:,0]
    radius=np.hypot(plus[:,1],plus[:,2])
    # Raw Gram and population row use the exact Gaussian radial second moment.
    G=3*((relu*weight)@relu.T+tau*((gate*(weight*a*a))@gate.T)*(grid@grid.T))
    q=3/PI*((relu*weight)@(radius+tau*a*a/radius))
    g=np.asarray(G,dtype=float)
    eig,U=np.linalg.eigh(g/n)
    if eig.min()<=0: raise ArithmeticError("rank-deficient quadrature design")
    pstat=np.linalg.solve(g,np.asarray(q,dtype=float)).astype(LD)
    Ystat=pstat@y
    def outputs(pop=False):
        left,right=particles[:p],particles[p:]
        # Use increments to form odd differences whenever both gates are on.
        # The circle integral uses a factored difference of squared radii.
        delta=left[:,1:]-right[:,1:]
        zleft=grid[:,0,None]*left[:,1]+grid[:,1,None]*left[:,2]
        zright=grid[:,0,None]*right[:,1]+grid[:,1,None]*right[:,2]
        both=(zleft>0)&(zright>0)
        hp,hm=np.maximum(0,zleft),np.maximum(0,zright)
        d=np.where(both,grid[:,0,None]*delta[:,0]+grid[:,1,None]*delta[:,1], hp-hm)
        al,ar=left[:,0]-a,right[:,0]+a
        f=((hp*al+hm*ar+d*a)@weight)*(3/(2*eps))
        if not pop:return f
        Rl,Rr=np.hypot(left[:,1],left[:,2]),np.hypot(right[:,1],right[:,2])
        dr=(delta*(left[:,1:]+right[:,1:])).sum(axis=1)/(Rl+Rr)
        return f,(weight@(al*Rl+ar*Rr+a*dr))*3/(2*eps*PI)
    f=outputs()
    t=0.
    # Stopping on both the residual and its projected contribution avoids a
    # false interpolated observable when low-mode cancellation is incomplete.
    tol=max(8e-11,float(eps)*2e-6)
    for count in range(16000):
        residual=y-f
        rms=float(np.sqrt(np.mean(residual**2)))
        if rms<tol: break
        h=step+growth*t
        # Frozen-initial-kernel exponential quadrature for the residual over
        # this step. The actual output and its residual are recomputed at
        # EVERY step. For eps=0 the integrated drive would be exact.
        integ=-np.expm1(-eig*h)/eig
        v=np.asarray((U@((U.T@np.asarray(residual,dtype=float))*integ))/n,dtype=LD)
        status=fn(n,len(particles),eps,tau,1.,grid,v,particles,faces)
        if status: raise ArithmeticError(f'particle step failure {status} at {(n,tau,float(eps),t)}')
        t+=h
        f=outputs()
        if t>2e6: raise ArithmeticError(f'residual plateau {rms} at {(n,tau,float(eps),t)}')
    else: raise ArithmeticError(f'step limit with rms={rms}')
    f,Y=outputs(True)
    correction=pstat@(f-y)
    scaled=n*n/eps*(Y-Ystat-correction)
    return dict(n=n,tau=tau,epsilon=float(eps),target=target,theta_order=theta_order,band_order=band_order,
                bulk_order=bulk_order,cutoff=cutoff,band_width=band_width,step=step,growth=growth,
                excluded_mass=excluded,pairs=p,steps=count,time=t,rms=rms,Y=float(Y),Z=float(Ystat),
                projection=float(correction),scaled_shift=float(scaled),
                locked_mass=float((weight@((faces[:p]>=0).astype(LD)+(faces[p:]>=0)))/2))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--library',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--grids',nargs='+',type=int,default=[3])
    p.add_argument('--taus',nargs='+',type=float,default=[.5,2.])
    p.add_argument('--epsilon',nargs='+',type=float,default=[.001,.0001])
    p.add_argument('--target',choices=('constant','cos'),default='cos')
    p.add_argument('--theta',type=int,default=6)
    p.add_argument('--band',type=int,default=4)
    p.add_argument('--bulk',type=int,default=4)
    p.add_argument('--step',type=float,default=.25)
    p.add_argument('--growth',type=float,default=.03)
    p.add_argument('--cutoff',type=float,default=50.)
    p.add_argument('--band-width',type=float,default=8.)
    args=p.parse_args()
    fn=bind(args.library)
    with args.output.open('w',newline='') as f:
        writer=None
        for n in args.grids:
            for eps in args.epsilon:
                for tau in args.taus:
                    row=endpoint(n,tau,eps,args.theta,args.band,args.bulk,args.cutoff,args.band_width,
                                 args.step,args.growth,args.target,fn)
                    if writer is None:
                        writer=csv.DictWriter(f,fieldnames=row);writer.writeheader()
                    writer.writerow(row);f.flush()

if __name__=='__main__': main()
