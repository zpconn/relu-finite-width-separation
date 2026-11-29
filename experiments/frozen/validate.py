"""Cross-check the sector solver against every-neuron Heun at a fixed time."""
import numpy as np
from sweep import bind

def check(n,m,tau,h,updates):
    rng=np.random.default_rng(123456)
    init=rng.standard_normal((m,3))
    angle=2*np.pi*np.arange(n)/n
    x=np.column_stack((np.cos(angle),np.sin(angle)))
    scale=np.sqrt(m)
    active=x@init[:,1:].T>0
    direction=init[:,1:]/np.linalg.norm(init[:,1:],axis=1)[:,None]
    def field(v):
        a,w=v[:,0],v[:,1:]
        feature=(x@w.T)*active
        residual=1+x[:,0]-(feature@a)/scale
        force=residual/(n*scale)
        return np.column_stack((force@feature,tau*a[:,None]*(active.T@(force[:,None]*x))))
    state=init.copy()
    for _ in range(updates):
        change=field(state)
        state+=h/2*(change+field(state+h*change))
    final=state[:,0]@np.sum(state[:,1:]*direction,axis=1)/(np.pi*scale)
    training=(x@state[:,1:].T*active)@state[:,0]/scale
    rms=np.mean((training-1-x[:,0])**2)**.5
    deficit=1-np.mean((x@init[:,1:].T*active)@init[:,0]/scale)
    live=state[:,0]@np.linalg.norm(state[:,1:],axis=1)/(np.pi*scale)
    actual=np.empty(5)
    bind()(n,m,init,x,tau,h,updates,0,actual)
    np.testing.assert_allclose(actual,[deficit,final,rms,updates,live],rtol=1e-11,atol=1e-13)

if __name__=='__main__':
    for n in (3,5,7):
        for tau in (.5,2):
            check(n,257,tau,.25,85)
    print('6 dense Heun comparisons passed.')
