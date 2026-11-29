"""Numerical checks of the algebraic identities in notes/smooth-theorem.md."""
from itertools import product

import numpy as np
from scipy.linalg import expm

def feature(theta,x,activation,initial_w):
    z=theta[1:]@x
    if activation=='frozen':
        g=float(initial_w@x>0)
        return g*z,g*x,np.zeros((2,2))
    g=1/(1+np.exp(-2*z))
    return np.log1p(np.exp(2*z))/2,g*x,2*g*(1-g)*np.outer(x,x)

def atom(theta,u,v,rate,act,w0):
    a=theta[0]
    h,dh,_=feature(theta,u,act,w0)
    k,dk,_=feature(theta,v,act,w0)
    return h*k+rate*a*a*(dh@dk)

def tensor(theta,u,v,l,tau,activation,w0):
    a=theta[0]
    h,dh,ddh=feature(theta,u,activation,w0)
    k,dk,ddk=feature(theta,v,activation,w0)
    s,ds,_=feature(theta,l,activation,w0)
    velocity=np.r_[s,tau*a*ds]
    grad_a=2*tau*a*(dh@dk)
    grad_w=k*dh+h*dk+tau*a*a*(ddh@dk+ddk@dh)
    return np.r_[grad_a,grad_w]@velocity,velocity

def drift_check(rng):
    max_err=0.
    for act in ('smooth','frozen'):
        for tau in (.5,2.):
            for _ in range(30):
                theta=rng.normal(size=3)
                u,v,l=rng.normal(size=(3,2))
                w0=rng.normal(size=2)
                value,vel=tensor(theta,u,v,l,tau,act,w0)
                reflected=theta*np.array([-1,1,1])
                twin,_=tensor(reflected,u,v,l,tau,act,w0)
                assert twin==-value
                observed=atom(theta+1j*1e-24*vel,u,v,tau,act,w0).imag/1e-24
                np.testing.assert_allclose(observed,value,rtol=1e-12,atol=1e-13)
                max_err=max(max_err,abs(value-observed))
    return max_err

def sign_check(rng):
    m,n=7,5
    scale=rng.normal(size=m)
    h=rng.normal(size=(n,m))
    y=1+np.cos(np.arange(n)*2*np.pi/n)
    z=h*abs(scale)/np.sqrt(m)
    signs=np.asarray(list(product((-1.,1.),repeat=m)))
    f=signs@z.T
    expected=y+(z@z.T).mean(axis=1)
    observed=((1-f.mean(axis=1))[:,None]*(y-f)).mean(axis=0)
    np.testing.assert_allclose(observed,expected,atol=2e-15)
    return np.max(abs(observed-expected))

def lorentz_check(rng):
    J=np.diag([1.,-1.,-1.])
    U=np.eye(3)
    for _ in range(12):
        v=rng.normal(size=2)/3
        A=np.zeros((3,3))
        A[0,1:]=A[1:,0]=v
        U=expm(A)@U
    error=np.max(abs(U@J@U.T-J))
    assert error<5e-13
    for _ in range(32):
        z=rng.normal(size=3)
        twin=z*np.array([-1,1,1])
        actual=(U[0]@z)**2+(U[0]@twin)**2
        expected=2*(U[0,0]*z[0])**2+2*(U[0,1:]@z[1:])**2
        np.testing.assert_allclose(actual,expected,rtol=2e-14)
        assert actual>=2*z[0]**2
    return error

if __name__=='__main__':
    rng=np.random.default_rng(190392)
    print('maximum drift tensor complex-step error', drift_check(rng))
    print('exhaustive readout-sign conditioning error', sign_check(rng))
    print('Lorentz product form error', lorentz_check(rng))
