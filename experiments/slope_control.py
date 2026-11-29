"""Leave-one-neuron-out control for the i.i.d. slope numerator."""
import numpy as np
from scipy.special import expit, ndtr
from kernel_reference import gram, radial_mean, weight


def features(z, activation, param):
    if activation == "relu":
        return z.clip(0), z > 0
    if activation == "leakyrelu":
        return np.where(z > 0, z, param * z), np.where(z > 0, 1, param)
    if activation == "relu2":
        h = z.clip(0)
        return h*h, 2*h
    if activation == "softplus":
        return np.logaddexp(0, param*z) / param, expit(param*z)
    if activation == "gelu":
        cdf = ndtr(z)
        return z*cdf, cdf + z*np.exp(-z*z/2)/np.sqrt(2*np.pi)
    raise ValueError(activation)


def control(theta, x, activation, param, *, chunk=8192):
    """Return (X, C, D_static) with E[C]=0 for D=N²(Y_slow-Y_fast).

    Subtract C from X*D when estimating the slope numerator. See notes/inference.md.
    theta contains i.i.d. natural (a,wx,wy) draws; do not pass mirrored neurons.
    """
    n, m = len(x), len(theta)
    scale = np.sqrt(m)
    initial = np.zeros(n)
    for start in range(0, m, chunk):
        a, w = theta[start:start+chunk, 0], theta[start:start+chunk, 1:]
        h, _ = features(w @ x.T, activation, param)
        initial += a @ h / scale
    residual = 1 + x[:, 0] - initial
    deficit = residual.mean()
    metrics = [(tau, weight(n, tau, activation, param),
                np.linalg.solve(gram(n, tau, activation, param), np.eye(n)))
               for tau in (0.5, 2.0)]
    result = 0.
    train = np.zeros((2, n, n))
    cross = np.zeros((2, n))
    cosines = x @ x.T
    for start in range(0, m, chunk):
        rows = theta[start:start+chunk]
        a, w = rows[:, 0], rows[:, 1:]
        r = np.linalg.norm(w, axis=1)
        mu, dmu = radial_mean(r, activation, param)
        radial = w * np.divide(dmu, r, out=np.zeros_like(r), where=r != 0)[:, None]
        h, dh = features(w @ x.T, activation, param)
        mean_h = h.mean(axis=1)
        mean_grad = (dh @ x) / n
        leave_residual = residual + (a / scale)[:, None]*h
        leave_deficit = deficit + a*mean_h/scale
        ah = a[:, None] * dh
        train[0] += h.T @ h
        train[1] += (ah.T @ ah)*cosines
        cross[0] += mu @ h
        cross[1] += (a*a) @ (dh*(radial @ x.T))
        for tau, b, inverse in metrics:
            projected = (mu-b*mean_h)[:, None]*h
            projected += (tau*a**2)[:, None]*dh*((radial-b*mean_grad) @ x.T)
            inner = np.einsum('ij,ij->i', projected, leave_residual @ inverse.T)
            sign = 1 if tau == 0.5 else -1
            result += sign * (leave_deficit @ inner)
    endpoints = [(cross[0]+tau*cross[1]) @ np.linalg.solve(train[0]+tau*train[1], residual)
                 for tau in (0.5, 2.0)]
    return deficit, result * n**2 / m, n*n*(endpoints[0]-endpoints[1])
