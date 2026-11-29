"""Semigroup, contact, exact motion and independent RK checks of the frozen-residual solver."""
import argparse
import ctypes
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp


def load(path, kind):
    dll = ctypes.CDLL(str(path.resolve()))
    real = ctypes.c_longdouble if kind == np.longdouble else ctypes.c_double
    fn = dll.particles_step if kind == np.longdouble else dll.particles_step64
    vec=np.ctypeslib.ndpointer(dtype=kind, flags='C_CONTIGUOUS')
    ints=np.ctypeslib.ndpointer(dtype=np.int32, flags='C_CONTIGUOUS')
    fn.argtypes=[ctypes.c_int,ctypes.c_int,real,real,real,vec,vec,vec,ints]
    fn.restype=ctypes.c_int
    return fn


def check(path, kind):
    step=load(path,kind)
    angles=np.arange(3,dtype=kind)*2*np.arccos(kind(-1))/3
    grid=np.column_stack((np.cos(angles),np.sin(angles)))
    def advance(rows,v,t,face=None,tau=1.,eps=1.):
        p=np.asarray(rows,dtype=kind).copy()
        f=np.full(len(p),-1,np.int32) if face is None else face.copy()
        rc=step(3,len(p),eps,tau,t,grid,np.array(v,dtype=kind),p,f)
        assert rc==0, rc
        return p,f
    # On an open sector the reduction to a hyperbolic rotation is exact.
    p,f=advance([[.5,2,.01]],[1,0,0],.3)
    np.testing.assert_allclose(p[0],[.5*np.cosh(.3)+2*np.sinh(.3),2*np.cosh(.3)+.5*np.sinh(.3),.01],rtol=2e-15)
    # Off force at x_0 has normal +1, on force -1, with a positive readout.
    v=[-2,-2,0]
    p,f=advance([[1.,0.,1.],[1.,-.001,1.],[1.,.001,1.]],v,.1)
    assert np.all(f==0) and np.all(p[:,1]==0)
    np.testing.assert_allclose(p[0,[0,2]],np.exp(-np.sqrt(3.)*.1),rtol=2e-15)
    # If a reverses on the sliding face, follow the specified immediate positive release.
    p,f=advance([[.1,0.,1.]],v,.2)
    assert p[0,0]<0 and p[0,1]>0 and f[0]==-1
    # Independent RK integration of genuine transverse crossings.
    iv=[.85,-.04,1.2]; v=[1.,-2.,0.]
    p,f=advance([iv],v,.12)
    x=grid.astype(float)
    def rhs(t,theta):
        a=theta[0];w=theta[1:]; score=(np.asarray(v)*((x@w)>0))@x
        return np.r_[score@w,a*score]
    ref=solve_ivp(rhs,(0,.12),iv,method='DOP853',rtol=3e-13,atol=1e-15,max_step=.003).y[:,-1]
    assert p[0,1]>0
    np.testing.assert_allclose(p[0],ref,rtol=2e-11,atol=2e-12)
    # The normalized solver composes with the same residual, including contact transitions.
    initial=np.array([[.1,0.,1.],[1.,.001,1.],[1.,-.001,1.],[-.19,.04,2.]],dtype=kind)
    p,f=advance(initial,[-2,-2,0],.3)
    q,g=advance(initial,[-2,-2,0],.049)
    q,g=advance(q,[-2,-2,0],.251,g)
    np.testing.assert_allclose(p,q,rtol=2e-15,atol=2e-15)
    np.testing.assert_array_equal(f,g)
    np.testing.assert_allclose(p[:,0]**2-(p[:,1:]**2).sum(axis=1),initial[:,0]**2-(initial[:,1:]**2).sum(axis=1),atol=2e-14)
    # Exercise the batch cache (>=64 particles), then force the scalar path for each.
    rng=np.random.default_rng(11423)
    initial=rng.normal(size=(100,3)).astype(kind)
    many,faces=advance(initial,[.19,-.25,.53],.31,eps=.1)
    for i,row in enumerate(initial):
        individual,face=advance([row],[.19,-.25,.53],.31,eps=.1)
        np.testing.assert_allclose(many[i],individual[0],rtol=2e-15,atol=2e-15)
        assert faces[i]==face[0]
    # A particle moving radially to the origin must report a competing face.
    rc=step(3,1,1.,1.,1.,grid,np.array([-1,0,0],dtype=kind),np.array([[3,1,0]],dtype=kind),np.array([-1],dtype=np.int32))
    assert rc==2, rc


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',type=Path,required=True)
    args=parser.parse_args()
    for kind in (np.float64,np.longdouble):
        check(args.library,kind)
    print('Both precisions passed closed-form, crossing, sliding, readout-turn, semigroup, balance, and origin checks.')
