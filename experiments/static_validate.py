"""Independent small-system checks of experiment 1C."""

from itertools import product

import numpy as np

from static_ntk import estimate, geometry, prefactor, seed_rows, statistics


def check_jacobian():
    n, m, seed = 5, 73, 2
    x = geometry(n)[0]
    row, = seed_rows(seed, (m,), (n,), block=19)
    vals = np.random.default_rng(np.random.SeedSequence([229731, seed, 0])).standard_normal((m,3))
    a, w = vals[:,0], vals[:,1:]
    phi = np.arange(8192) * 2*np.pi / 8192
    circle = np.column_stack((np.cos(phi), np.sin(phi)))
    for tau, field in [(0.5,'Z_slow'), (2,'Z_fast')]:
        def jac(nodes):
            z = nodes @ w.T
            ha = np.maximum(z,0.)
            hw = (np.sqrt(tau)*a*(z>0))[:,:,None]*nodes[:,None,:]
            return np.column_stack((ha, hw.reshape(len(nodes), -1))) / np.sqrt(m)
        grid = jac(x)
        # Directly average prediction and gradient over independent circle nodes.
        pop = jac(circle).mean(axis=0)
        f0 = np.maximum(x @ w.T, 0.) @ a / np.sqrt(m)
        q0 = (np.maximum(circle @ w.T, 0.) @ a).mean()/np.sqrt(m)
        z = q0 + pop @ grid.T @ np.linalg.solve(grid @ grid.T, 1+x[:,0]-f0)
        np.testing.assert_allclose(z, row[field], atol=4e-5, rtol=0)


def check_sign_conditioning():
    n,m = 3,9
    x = geometry(n)[0]
    v = np.random.default_rng(3302).standard_normal((m,3))
    scores = []
    for signs in product((-1.,1.), repeat=m):
        signed = v.copy()
        signed[:,0] *= signs
        row = estimate(n,m,0,statistics(signed,x))
        scores.append(row['raw_score'])
    np.testing.assert_allclose(np.mean(scores), row['conditional_score'], atol=1e-13)


if __name__ == '__main__':
    check_jacobian()
    check_sign_conditioning()
    for n in (3,5,7):
        np.testing.assert_allclose(prefactor(n,12), prefactor(n,24), atol=1e-12)
    print('1C checks passed: full feature-space Jacobian, sign enumeration, angular quadrature')
