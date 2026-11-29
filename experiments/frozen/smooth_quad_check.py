"""Independent small weighted-neuron check of the smooth quadrature dynamics."""
import math
import numpy as np
import torch
from scipy.integrate import solve_ivp
from scipy.special import expit, ndtr
from smooth_quadrature import QuadratureFlow, rule, radial_mean, etd4_step

def check(activation, param):
    n, m, tau = 3, 8192, 2.
    eps = m**-.5
    a, wx, wy, weights = rule(n, 'coarse')
    net = QuadratureFlow(n,m,tau,activation,param,'coarse','cpu')
    theta0 = np.stack((np.stack((a,-a)), np.stack((wx,wx)), np.stack((wy,wy))))
    grid = np.column_stack((net.x.numpy(),net.y.numpy()))
    def dense(theta, rhs=True):
        a, wx, wy = theta.reshape(3,2,-1)
        z = grid[:,0,None,None]*wx + grid[:,1,None,None]*wy
        if activation=='softplus':
            values = np.logaddexp(0.,param*z)/param
            derivative = expit(param*z)
        else:
            values = z*ndtr(z)
            derivative = ndtr(z) + z*np.exp(-z*z/2)/math.sqrt(2*math.pi)
        f = (a*values).sum(axis=1)@weights/(2*eps)
        if not rhs:
            return f-1-grid[:,0]
        r = -(f-1-grid[:,0])*eps/n
        return np.stack((np.einsum('i,ibj->bj',r,values),
                         tau*a*np.einsum('i,ibj->bj',r*grid[:,0],derivative),
                         tau*a*np.einsum('i,ibj->bj',r*grid[:,1],derivative))).ravel()
    rng=np.random.default_rng(3313)
    d = rng.normal(size=theta0.shape)*.04
    theta = theta0 + eps*d*np.array([1,math.sqrt(tau),math.sqrt(tau)])[:,None,None]
    v = torch.as_tensor((net.sqrtq.numpy()*d).ravel())
    resid, force, jac = net.rhs(v, True)
    np.testing.assert_allclose(resid.numpy(),dense(theta,False),atol=5e-14)
    fref = dense(theta).reshape(3,2,-1)*net.sqrtq.numpy()/eps
    fref[1:]/=math.sqrt(tau)
    np.testing.assert_allclose(force.numpy(),fref.ravel(),atol=2e-15)
    q=radial_mean(np.hypot(theta[1],theta[2]),activation,param)[0]
    np.testing.assert_allclose(net.population(v),(theta[0]*q).sum(axis=0)@weights/(2*eps),atol=2e-13)
    # Compare endpoints against an independent physical-coordinate integrator
    # at a common finite horizon before roundoff or stopping rules dominate.
    end=64.
    ode=solve_ivp(lambda t,y:dense(y),(0,end),theta0.ravel(),method='DOP853',atol=1e-14,rtol=2e-13)
    if not ode.success:
        raise ArithmeticError(ode.message)
    final=ode.y[:,-1].reshape(theta0.shape)
    exact=(final[0]*radial_mean(np.hypot(final[1],final[2]),activation,param)[0]).sum(axis=0)@weights/(2*eps)
    p=torch.zeros_like(v)
    t=0.
    while t<end:
        residual, force, jac=net.rhs(p,True)
        step=min(.0625*(1+t),end-t)
        p=etd4_step(net,p,force,jac,step)
        t+=step
    delta=net.population(p)-exact
    if abs(delta)>5e-10:
        raise ValueError(delta)
    print(activation, param, 'finite-time direct DOP853 difference:', delta)

if __name__=='__main__':
    torch.set_num_threads(1)
    for act,beta in [('softplus',2.),('softplus',5.),('gelu',0.)]:
        check(act,beta)
