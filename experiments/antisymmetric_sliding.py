"""Independent event-resolved Heun integration with attracting-face occupation."""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import comb
from pathlib import Path

import numpy as np

import antisymmetric as run


class AmbiguousFace(RuntimeError):
    pass


def first_quadratic_exit(c, l, q):
    """First downward zero of c+l*s+q*s² in [0,1], or inf. Arrays are signed."""
    c = np.maximum(0.,c)
    endpoint = c+l+q
    margin = 5e-15*(1.+np.abs(c)+np.abs(l)+np.abs(q))
    inside = (q>0) & (l<0) & (-l<2*q)
    minimum = endpoint.copy()
    minimum[inside] = c[inside] - l[inside]**2/(4*q[inside])
    idx = np.nonzero(minimum < -margin)
    roots=np.full(c.shape,np.inf)
    if len(idx[0]):
        C,L,Q=c[idx],l[idx],q[idx]
        discriminant=np.sqrt(np.maximum(0.,L*L-4*C*Q))
        r=np.zeros(len(C))
        decreasing=L<0
        r[decreasing]=2*C[decreasing]/(-L[decreasing]+discriminant[decreasing])
        r[~decreasing]=(-L[~decreasing]-discriminant[~decreasing])/(2*Q[~decreasing])
        roots[idx]=np.clip(r,0.,1.)
    return roots


@lru_cache
def bernstein_matrix(degree):
    return np.array([[comb(i,j)/comb(degree,j) if i>=j else 0
                      for i in range(degree+1)] for j in range(degree+1)])


def polynomial_exits(coeff):
    """Find a first positive-to-negative transition; certify no exit by convex hull."""
    degree=coeff.shape[1]-1
    bernstein=coeff@bernstein_matrix(degree)
    scale=np.max(np.abs(bernstein),axis=1)
    # Signs at floating zero can differ between the quartic assembly and the
    # event refinement. Tolerance scales with the normal velocity.
    candidates=np.flatnonzero(np.min(bernstein,axis=1) < -2e-12*scale)
    out=np.full(len(coeff),np.inf)
    for j in candidates:
        c=coeff[j].copy()
        if c[0]<0 and c[0]>-1e-10*scale[j]:
            c[0]=0.
        if c[0]<0:
            out[j]=0.
            continue
        if np.min(bernstein[j])>=0: continue
        rs=np.polynomial.polynomial.polyroots(c)
        real=sorted(float(z.real) for z in rs if abs(z.imag)<1e-8 and -1e-10<=z.real<=1)
        for k,s in enumerate(real):
            until=real[k+1] if k+1<len(real) else 1.
            if np.polynomial.polynomial.polyval(.5*(max(s,0.)+until),c)<0:
                out[j]=max(s,0.)
                break
    return out


def fixed_derivative(p, x, y, gates, locked, faces):
    a,w=p[:,0],p[:,1:]
    z=w@x.T
    h=z*gates
    r=(y-a@h/np.sqrt(len(a)))/(len(x)*np.sqrt(len(a)))
    force=(gates*r)@x
    if len(locked):
        normals=x[faces]
        normal=np.einsum('ij,ij->i',force[locked],normals)
        force[locked]-=normal[:,None]*normals
    return np.column_stack((h@r,force*a[:,None])),r


def normal_exits(p, d, e, projections, x, y, gates, locked, faces):
    # Residual along the quadratic dense parameter curve has degree four.
    n,m=len(x),len(p)
    a0,a1,a2=p[:,0],d[:,0],e[:,0]
    z0,z1,z2=(z*gates for z in projections)
    r=np.array([y-(a0@z0)/np.sqrt(m), -(a1@z0+a0@z1)/np.sqrt(m),
                -(a2@z0+a1@z1+a0@z2)/np.sqrt(m),
                -(a2@z1+a1@z2)/np.sqrt(m), -(a2@z2)/np.sqrt(m)])
    # A common positive scaling of the residual can be omitted from sign tests.
    ambient=(gates[locked]*(x[faces]@x.T))@r.T
    sign=np.sign(a0[locked])
    inactive=sign[:,None]*ambient
    active=-sign[:,None]*(ambient+r.T[faces])
    readout=np.stack((a0[locked],a1[locked],a2[locked]),axis=1)*sign[:,None]
    return polynomial_exits(inactive),polynomial_exits(active),polynomial_exits(readout)


def trace(x, initial, y, tau, step, horizon):
    m,n=len(initial),len(x)
    p=initial.copy()
    gates=p[:,1:]@x.T>0
    bound=np.full(m,-1)
    ever=np.zeros((m,n),bool)
    time=duration=0.
    count=release=simultaneous=0
    tiny=0
    while time < horizon-1e-12:
        h=min(step,horizon-time)
        locked=np.flatnonzero(bound>=0)
        faces=bound[locked]
        # fixed_derivative returns the rate-one hidden derivative.
        k1,_=fixed_derivative(p,x,y,gates,locked,faces)
        k1[:,1:]*=tau
        k2,_=fixed_derivative(p+h*k1,x,y,gates,locked,faces)
        k2[:,1:]*=tau
        d=h*k1
        e=.5*h*(k2-k1)
        z=p[:,1:]@x.T
        dz=d[:,1:]@x.T
        ez=e[:,1:]@x.T
        signed=2*gates.astype(float)-1.
        hits=first_quadratic_exit(signed*z,signed*dz,signed*ez)
        hits[locked,faces]=np.inf
        left=right=readout=np.empty(0)
        if len(locked):
            left,right,readout=normal_exits(p,d,e,(z,dz,ez),x,y,gates,locked,faces)
        candidates=[hits.min(),left.min(initial=np.inf),right.min(initial=np.inf),readout.min(initial=np.inf)]
        event=min(candidates)
        part=min(1.,event)
        dt=part*h
        p=p+part*(d+part*e)
        if len(locked):
            # Projection eliminates roundoff drift while on a clamped face.
            normals=x[faces]
            dist=np.einsum('ij,ij->i',p[locked,1:],normals)
            p[locked,1:]-=dist[:,None]*normals
        time+=dt
        duration+=dt*len(locked)
        tiny=tiny+1 if dt<1e-12 else 0
        if tiny>10: raise AmbiguousFace(f"zero-time event cycle at {time}")
        if not np.isfinite(event): continue
        tol=2e-11
        if np.any(readout<=event+tol):
            raise AmbiguousFace(f"attracting readout changes sign at {time}")
        outgoing_left=locked[left<=event+tol]
        outgoing_right=locked[right<=event+tol]
        hit,face=np.nonzero(hits<=event+tol)
        ids=np.r_[hit,outgoing_left,outgoing_right]
        simultaneous+=int(len(ids)>1)
        if len(np.unique(ids))!=len(ids) or np.any(bound[hit]>=0):
            raise AmbiguousFace(f"competing events at {time:.8g}, neuron(s) {ids.tolist()}, norms {np.linalg.norm(p[ids,1:],axis=1).tolist()}, prior faces {bound[ids].tolist()}")
        for ids,active in [(outgoing_left,False),(outgoing_right,True)]:
            gates[ids,bound[ids]]=active
            bound[ids]=-1
            release+=len(ids)
        if len(hit):
            # Only active off-face grid nodes contribute to the ambient push.
            normals=x[face]
            p[hit,1:]-=np.einsum('ij,ij->i',p[hit,1:],normals)[:,None]*normals
            _,r=fixed_derivative(p,x,y,gates,locked,faces)
            for j,i in zip(hit,face):
                gate=gates[j].copy()
                gate[i]=False
                u=((gate*r)@x)@x[i]
                off,on=p[j,0]*u,p[j,0]*(u+r[i])
                if off>=0 and on<=0:
                    gates[j,i]=False
                    bound[j]=i
                    ever[j,i]=True
                    count+=1
                elif off>0 and on>0:
                    gates[j,i]=True
                elif off<0 and on<0:
                    gates[j,i]=False
                else:
                    raise AmbiguousFace(f"repelling or grazing face at {time}")
    a,w=p[:,0],p[:,1:]
    Y=a@np.linalg.norm(w,axis=1)/(np.pi*np.sqrt(m))
    rms=np.linalg.norm(np.maximum(w@x.T,0).T@a/np.sqrt(m)-y)/np.sqrt(n)
    return dict(clamped_Y=Y,rms=rms,contact_time=duration,
                occupied_face_time_fraction=duration/(m*n*horizon),
                distinct_contact_faces=ever.sum(),distinct_contact_fraction=ever.mean(),
                arrivals=count,releases=release,simultaneous_events=simultaneous)


def experiment(task):
    n,m,seed,target,tau,step,horizon=task
    x,p=run.initial_data(n,m,seed)
    y=np.ones(n) if target=='constant' else 1+x[:,0]
    q=p.copy()
    updates=run.FLOW(n,m,q,x,y,tau,step,round(horizon/step),0.,None)
    assert updates*step==horizon
    native=q[:,0]@np.linalg.norm(q[:,1:],axis=1)/(np.pi*np.sqrt(m))
    row=dict(n=n,m=m,seed=seed,target=target,tau=tau,step=step,horizon=horizon,heun_Y=native)
    try:
        row.update(trace(x,p,y,tau,step,horizon))
        row['scaled_difference']=n*n*(row['clamped_Y']-native)
        row['status']='ok'
    except AmbiguousFace as error:
        row['status']=str(error)
    return row


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--workers',type=int,default=4)
    parser.add_argument('--seeds',type=int,default=2)
    parser.add_argument('--horizon',type=float,default=32.)
    parser.add_argument('--steps',type=float,nargs='+',default=[.25,.125,.0625])
    parser.add_argument('--grids',type=int,nargs='+',default=[3,5])
    parser.add_argument('--widths',type=int,nargs='+',default=[512,2048])
    args=parser.parse_args()
    tasks=((n,m,s,t,2.,h,args.horizon) for s in range(args.seeds)
           for n in args.grids for m in args.widths for t in run.TARGETS for h in args.steps)
    fields=['n','m','seed','target','tau','step','horizon','heun_Y','clamped_Y','rms',
            'contact_time','occupied_face_time_fraction','distinct_contact_faces',
            'distinct_contact_fraction','arrivals','releases','simultaneous_events','scaled_difference','status']
    with args.output.open('x',newline='') as f, ProcessPoolExecutor(
        args.workers,initializer=run.setup,initargs=(args.library,)
    ) as pool:
        writer=csv.DictWriter(f,fieldnames=fields)
        writer.writeheader()
        for row in pool.map(experiment,tasks):
            writer.writerow(row)
            f.flush()


if __name__=='__main__':
    main()
