"""Check layer and projection conventions from explicit feature Jacobians."""
import numpy as np
from kernel_drift import snapshot
from kernel_reference import weight

def main():
    rng = np.random.default_rng(1779)
    n, m = 5, 128
    t = 2*np.pi*np.arange(n)/n
    x = np.column_stack([np.cos(t), np.sin(t)])
    p0 = rng.normal(size=(m,3))
    on0 = p0[:, 1:] @ x.T > 0
    p = p0 + 0.2*rng.normal(size=p0.shape)
    A, q, energy, f, Y = snapshot(p,x,on0)
    z = p[:, 1:] @ x.T
    gate = z > 0
    radius = np.linalg.norm(p[:, 1:], axis=1)
    frow = (radius/np.pi)[:,None]
    drow = p[:,:1] * p[:, 1:] / (np.pi*radius[:,None])
    for i, (J, pop) in enumerate((
        (z.T.clip(0)[:,:,None], frow),
        ((gate * p[:,:1]).T[:,:,None] * x[:,None], drow),
        ((on0 * p[:,:1]).T[:,:,None] * x[:,None], drow),
    )):
        jac = J.reshape(n,-1) / np.sqrt(m)
        population = pop.ravel() / np.sqrt(m)
        np.testing.assert_allclose(A[i], jac @ jac.T/n, atol=3e-16)
        np.testing.assert_allclose(q[i], population @ jac.T/n, atol=3e-16)
        np.testing.assert_allclose(energy[i], np.linalg.norm(population-jac.mean(axis=0))**2, atol=3e-16)
    # Differentiate Y-p(f-y) in the actual gradient direction, including both rates.
    tau = 2.
    res = f - (1+x[:,0])
    b = weight(n,tau,"relu")
    direction = np.column_stack((z.clip(0) @ (-res),
                                 tau*p[:,:1] * ((gate*(-res))@x))) / (n*np.sqrt(m))
    expected = -(q[0]+tau*q[1] - b*(A[0]+tau*A[1]).mean(axis=0)) @ res
    eps = 1e-5
    values = []
    for v in (p-eps*direction,p+eps*direction):
        *_, fv, yv = snapshot(v,x,on0)
        values.append(yv-b*fv.mean())
    np.testing.assert_allclose((values[1]-values[0])/(2*eps), expected, atol=3e-10,rtol=0)
    print("All three kernel channels and the signed projection derivative passed.")

if __name__ == "__main__":
    main()
