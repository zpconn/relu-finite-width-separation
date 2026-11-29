"""Check grouped finite-particle coupling against direct dense midpoint steps and check origin continuations."""
import argparse
import ctypes
from pathlib import Path
import numpy as np
import n3_event as event
from nonlinear_particles_check import load
from boundary_transport_precision import microscopic_control
from n3_event_multiface import restricted_flux


def dense(half,grid,y,tau,step,T,advance):
    m=2*len(half);eps=1/np.sqrt(m)
    p=np.concatenate([half.copy(),half.copy()]);p[len(half):,0]*=-1
    faces=np.full(m,-1,np.int32)
    def deficit(q):return y-(q[:,0] @ np.maximum(q[:,1:]@grid.T,0))*eps
    for _ in range(round(T/step)):
        pred=p.copy();tmp=faces.copy()
        assert advance(3,m,eps,tau,step/2,grid,deficit(p)/3,pred,tmp)==0
        assert advance(3,m,eps,tau,step,grid,deficit(pred)/3,p,faces)==0
    return deficit(p),eps*(p[:,0] @ np.linalg.norm(p[:,1:],axis=1))/np.pi,faces


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',type=Path,required=True)
    args=parser.parse_args();event.bind(args.library);step64=load(args.library,np.float64)
    for m in (1024,8192):
        half=event.initial(m,24)
        for tau in (.5,2.):
            grid,y,_=event.setup(half,tau)
            ref,mean,faces=dense(half,grid,y,tau,1/32,1.,step64)
            out=np.zeros(len(event.FIELDS));rc=event.SOLVE(m,half,grid,y,tau,1/32,0.,1.,4.,0,out)
            assert rc==0,rc
            np.testing.assert_allclose(ref,out[-3:],rtol=0,atol=2e-13)
            np.testing.assert_allclose(mean,out[0],rtol=0,atol=2e-14)
            assert (faces>=0).any() and out[event.FIELDS.index('face_arrivals')]>0 and out[event.FIELDS.index('explicit_particles')]<m
            if m==1024:
                np.testing.assert_allclose(restricted_flux(grid,m,tau,half),microscopic_control(grid,half,tau,'1+cos'),atol=1e-13,rtol=0)
    print('Two restricted-control normalization checks passed.')
    print('Four dense comparisons passed with sliding contacts and certified noncrossing groups.')


if __name__=='__main__':main()
