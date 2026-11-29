"""Compare full Gram and population row to independent angular and radial integrals."""
from math import cos, exp, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.special import expit, ndtr, roots_legendre

from kernel_reference import ACTIVATIONS, gram, modes, radial_mean


def check_softplus_pair(n, beta):
    # Independent product Gauss-Legendre integration in polar coordinates.
    # Split at each cosine zero, retaining the actual angular offset in both factors.
    def components(order, theta):
        nodes, weights = roots_legendre(order)
        radius = 6 * (1 + nodes)[:, None]
        radial_prob = 6 * weights * radius[:, 0] * np.exp(-radius[:, 0]**2 / 2)
        breaks = sorted({0, 2*pi, pi/2, 3*pi/2, (pi/2 - theta) % (2*pi),
                         (3*pi/2 - theta) % (2*pi)})
        total = np.zeros(2)
        for lo, hi in zip(breaks, breaks[1:]):
            angles = lo + (hi-lo) * (1+nodes) / 2
            wt = (hi-lo) * weights / (4*pi)
            z, v = beta * radius * np.cos(angles), beta * radius * np.cos(angles + theta)
            f = (np.logaddexp(0, z) / beta) * (np.logaddexp(0, v) / beta)
            h = expit(z) * expit(v) * cos(theta)
            total += [radial_prob @ f @ wt, radial_prob @ h @ wt]
        return total

    for k in range(n // 2 + 1):
        theta = k * 2 * pi / n
        a, h = components(120, theta)
        np.testing.assert_allclose(components(80, theta), (a, h), rtol=0, atol=5e-13)
        for tau in (0.5, 2.0):
            np.testing.assert_allclose(a + tau*h, gram(n, tau, "softplus", beta)[0,k],
                                       rtol=0, atol=5e-13)


def check_radial(name, param):
    def value(z):
        if name == "relu":
            return max(0, z), float(z > 0)
        if name == "leakyrelu":
            return max(param*z, z), 1 if z > 0 else param
        if name == "relu2":
            return max(0, z)**2, 2*max(0, z)
        if name == "gelu":
            return z*ndtr(z), ndtr(z) + z*exp(-z**2/2)/sqrt(2*pi)
        return np.logaddexp(0, param*z) / param, expit(param*z)

    for r in (0.031, 0.674, 2.754, 8.277):
        def integrand(t, k):
            v, d = value(r*cos(t))
            return (v if k == 0 else d*cos(t))/pi

        pair = [quad(integrand, 0, pi, args=(k,), points=[pi/2],
                     epsabs=1e-13, epsrel=1e-13)[0] for k in (0, 1)]
        np.testing.assert_allclose(radial_mean(r, name, param), pair, atol=1e-12, rtol=0)


if __name__ == "__main__":
    for name, p in ACTIVATIONS:
        check_radial(name, p)
        for n in (3, 5, 7):
            if name == "softplus":
                check_softplus_pair(n, p)
            v = modes(n, name, p)
            for tau in (0.5, 2.0):
                k = gram(n, tau, name, p)
                full = np.linalg.solve(k, np.full(n, v.feature + tau*v.hidden))
                np.testing.assert_allclose(full, v.weight(tau)/n, atol=5e-13, rtol=0)
    print("27 activation/grid cells passed kernel and radial checks.")
