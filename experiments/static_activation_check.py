"""Check the generic quadratic control against literal single-neuron Jacobians."""

import numpy as np

from kernel_reference import ACTIVATIONS, radial_mean
from slope_control import features
from static_activation import design, reduce_block, summarize_cell


def check(act, param, n=5, m=95, mirror=False):
    rng = np.random.default_rng(412)
    draws = rng.standard_normal((m,3))
    a, w = draws[:,0], draws[:,1:]
    r = np.linalg.norm(w,axis=1)
    mu,dr = radial_mean(r,act,param)
    stats = reduce_block(draws,n,act,param,mu,dr,r,mirror)
    row = summarize_cell(stats,n,2*m if mirror else m,0,act,param,mirror)
    x, cos, cq, copies = design(n,act,param,mirror)
    y = 1 + x[:,0]
    h,dh = features(w @ x.T, act,param)
    num, z = [], []
    for cp in copies:
        js = np.concatenate((h[:,:,None],
                             np.sqrt(cp.tau)*a[:,None,None]*dh[:,:,None]*x[None,:,:]),axis=2)
        pj = np.column_stack((mu,np.sqrt(cp.tau)*(a*dr/r)[:,None]*w))
        k = js @ np.swapaxes(js,1,2)
        q = np.einsum('mnd,md->mn',js,pj)
        vj = q-cp.b*k.mean(axis=1)
        bj = vj @ cp.inv
        c = ((a*a)*h.mean(axis=1))[:,None]*h
        if mirror:
            c = np.zeros_like(c)
        nj = c-cq - (k-cp.k) @ cp.v
        linear = bj.mean(axis=0)
        drift = np.linalg.solve(k.mean(axis=0), vj.mean(axis=0))
        # Literal off-diagonal U-statistic with 1/m² normalization.
        direct = bj @ nj.T
        centered_quad = (direct.sum()-direct.trace()) / m**2
        num.append(drift @ (y+c.mean(axis=0))-linear @ (y+cq)-centered_quad)
        raw_p = np.linalg.solve(k.mean(axis=0),q.mean(axis=0))
        z.append(raw_p @ y if mirror else np.dot(a,mu)/np.sqrt(m) + raw_p @ (y - (a @ h)/np.sqrt(m)))
    np.testing.assert_allclose(row['controlled_score'], n*n*(num[1]-num[0]), atol=2e-9)
    np.testing.assert_allclose(row['D_static'], n*n*(z[0]-z[1]), atol=2e-10)


if __name__ == '__main__':
    for act,param in ACTIVATIONS:
        check(act,param)
        check(act,param,mirror=True)
    print('All activation static solves and off-diagonal controls verified')
