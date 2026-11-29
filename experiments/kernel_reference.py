"""Constant-mode alias weights of two-layer circle kernels (standard Gaussian weights)."""
import argparse
import csv
from functools import lru_cache
from typing import NamedTuple

import numpy as np
from scipy.integrate import quad
from scipy.interpolate import CubicHermiteSpline
from scipy.special import expit, ive, ndtr, roots_legendre


class Modes(NamedTuple):
    feature: float
    hidden: float
    feature_excess: float
    hidden_excess: float

    def weight(self, tau):
        numerator = self.feature + tau * self.hidden
        return numerator / (numerator + self.feature_excess + tau * self.hidden_excess)

    def slope(self, n):
        # Algebraically cancel the common part before subtracting near-unit weights.
        det = self.feature * self.hidden_excess - self.hidden * self.feature_excess
        a = self.feature + self.feature_excess
        h = self.hidden + self.hidden_excess
        return 1.5 * n**2 * det / ((a + 0.5 * h) * (a + 2 * h))


def angular_pair(theta, activation):
    """Readout and hidden parts of K at angular distance theta in [0, pi]."""
    x = np.cos(theta)
    s = np.sin(theta)
    rf = (s + (np.pi - theta) * x) / (2 * np.pi)
    if activation == "relu":
        return rf, x * (np.pi - theta) / (2 * np.pi)
    if activation == "relu2":
        return ((3 * x * s + (np.pi - theta) * (1 + 2 * x**2)) / (2 * np.pi),
                4 * x * rf)
    if activation == "gelu":
        moment = 0.25 + np.arcsin(x / 2) / (2 * np.pi)
        density = 1 / (2 * np.pi * np.sqrt(4 - x**2))
        return x * moment + density, x * (moment + x * density * (1 + 1 / (4 - x**2)))
    raise ValueError(f"No closed kernel implemented for {activation}")


@lru_cache(maxsize=8)
def _softplus_spline(limit):
    """F(s) = E_theta log(1+exp(s cos(theta))) and F'(s), s >= 0."""
    grid = np.linspace(0, limit, 128 * limit + 1)
    # Quarter-circle symmetry removes the linear half of the activation.
    # Keep the transition near pi/2 resolved even outside typical Gaussian radii.
    nodes, weights = roots_legendre(max(64, int(8 * np.sqrt(limit))))
    cosine = np.cos((nodes + 1) * (np.pi / 4))
    weights /= 2
    moments = np.empty((len(grid), 3))
    for start in range(0, len(grid), 1024):
        sl = slice(start, start + 1024)
        z = grid[sl, None] * cosine
        sigmoid = expit(-z)
        moments[sl, 0] = (z / 2 + np.log1p(np.exp(-z))) @ weights
        moments[sl, 1] = ((0.5 - sigmoid) * cosine) @ weights
        moments[sl, 2] = (sigmoid * (1 - sigmoid) * cosine**2) @ weights
    return CubicHermiteSpline(grid, moments[:, :2], moments[:, 1:])


def radial_mean(radius, activation, param=0.0):
    """Return Q sigma(w.x) and its radius derivative. Accept scalars or arrays."""
    r = np.asarray(radius, dtype=float)
    if np.any(~np.isfinite(r)) or np.any(r < 0):
        raise ValueError("radius must be finite and nonnegative")
    if activation in ("relu", "leakyrelu"):
        factor = (1 if activation == "relu" else 1 - param) / np.pi
        return factor * r, np.full_like(r, factor)
    if activation == "relu2":
        return r**2 / 4, r / 2
    if activation == "gelu":
        arg = r**2 / 4
        b0 = ive(0, arg)
        return (r**2 * (b0 + ive(1, arg)) / (2 * np.sqrt(2 * np.pi)),
                r * b0 / np.sqrt(2 * np.pi))
    if activation != "softplus" or param <= 0:
        raise ValueError("Unknown activation or nonpositive softplus beta")
    s = param * r
    limit = 16 * max(1, int(np.ceil(s.max(initial=0) / 16)))
    values = _softplus_spline(limit)(s)
    return values[..., 0] / param, values[..., 1]


def _softplus_row(n, beta, order, rotations):
    nodes, weights = roots_legendre(order)
    radii = 6 * (nodes + 1)
    probabilities = 6 * weights * radii * np.exp(-radii**2 / 2)
    angles = np.arange(n * rotations) * (2 * np.pi / (n * rotations))
    cosines = np.cos(angles)
    row = np.zeros((2, n))
    # Circular autocorrelation evaluates all grid lags simultaneously.
    for r, prob in zip(radii, probabilities):
        z = r * cosines
        pair = np.array([np.logaddexp(0, beta * z) / beta, expit(beta * z)])
        spectrum = np.fft.rfft(pair)
        corr = np.fft.irfft(abs(spectrum)**2, n=len(z)) / len(z)
        row += prob * corr[:, ::rotations]
    row[1] *= cosines[::rotations]
    return row


@lru_cache(maxsize=None)
def _row(n, activation, param):
    angle = 2 * np.pi * np.minimum(np.arange(n), n - np.arange(n)) / n
    if activation == "softplus":
        prior = _softplus_row(n, param, 48, 64)
        for factor in (2, 4, 8, 16):
            refined = _softplus_row(n, param, 48 * factor, 64 * factor)
            if np.allclose(prior, refined, rtol=2e-12, atol=1e-14):
                return refined
            prior = refined
        raise RuntimeError("softplus kernel row quadrature failed to converge")
    if activation == "leakyrelu":
        a, h = angular_pair(angle, "relu")
        # sigma_gamma(z) = gamma z + (1-gamma) z_+: the residual term is linear.
        linear = param * np.cos(angle)
        return np.array([linear + (1 - param)**2 * a, linear + (1 - param)**2 * h])
    return np.array(angular_pair(angle, activation))


def gram(n, tau, activation, param=0.0):
    """Unnormalized population training Gram. Divide by n for the flow generator."""
    a, h = _row(n, activation, param)
    idx = np.arange(n)
    return (a + tau * h)[(idx[:, None] - idx) % n]


def polar_modes(n, activation, param, order, rotations):
    """Integrate squared means and rotation variances against Rayleigh radius."""
    nodes, weights = roots_legendre(order)
    radius = 6 * (1 + nodes)
    probabilities = 6 * weights * radius * np.exp(-radius**2 / 2)
    theta = np.arange(n * rotations) * (2 * np.pi / (n * rotations))
    cs, sn = np.cos(theta), np.sin(theta)
    total = np.zeros(4)
    for r, prob in zip(radius, probabilities):
        z = r * cs
        if activation == "softplus":
            features = np.logaddexp(0, param * z) / param
            derivatives = expit(param * z)
        elif activation == "gelu":
            phi = ndtr(z)
            features = z * phi
            derivatives = phi + z * np.exp(-z**2 / 2) / np.sqrt(2 * np.pi)
        else:
            raise ValueError(f"No polar quadrature implemented for {activation}")
        f = features.reshape(n, rotations).mean(axis=0)
        dx = (derivatives * cs).reshape(n, rotations).mean(axis=0)
        dy = (derivatives * sn).reshape(n, rotations).mean(axis=0)
        total += prob * np.array([f.mean()**2, dx.mean()**2 + dy.mean()**2,
                                  f.var(), dx.var() + dy.var()])
    return Modes(*total)


@lru_cache(maxsize=None)
def modes(n, activation, param=0.0):
    if n < 3 or n % 2 != 1:
        raise ValueError("The experiment uses odd grids with N >= 3")
    if activation == "leakyrelu":
        if not (0 <= param < 1):
            raise ValueError("LeakyReLU needs 0 <= gamma < 1")
        return Modes(*(v * (1 - param)**2 for v in modes(n, "relu")))
    if activation in ("softplus", "gelu"):
        if activation == "softplus" and param <= 0:
            raise ValueError("Softplus requires positive beta")
        prior = polar_modes(n, activation, param, 48, 64)
        for factor in (2, 4, 8, 16):
            refined = polar_modes(n, activation, param, 48 * factor, 64 * factor)
            if (np.allclose(refined, prior, rtol=1e-10, atol=1e-16) and
                    np.isclose(refined.slope(n), prior.slope(n), rtol=1e-10, atol=1e-14)):
                return refined
            prior = refined
        raise RuntimeError(f"Polar quadrature failed to converge at {n}, {activation}, {param}")
    q = {"relu": (2 / np.pi**2, 1 / np.pi**2), "relu2": (0.5, 0.5)}[activation]
    theta = 2 * np.pi * np.minimum(np.arange(n), n - np.arange(n)) / n
    a, h = angular_pair(theta, activation)
    return Modes(*q, a.mean() - q[0], h.mean() - q[1])


def weight(n, tau, activation, param=0.0):
    return modes(n, activation, param).weight(tau)


def coefficient(n, activation, param=0.0):
    return modes(n, activation, param).slope(n)


ACTIVATIONS = ([("relu", 0), ("relu2", 0), ("gelu", 0)]
               + [("softplus", b) for b in (2, 5, 20)]
               + [("leakyrelu", g) for g in (0.1, 0.25, 0.5)])


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--output", default="kernel-reference.csv")
    args.add_argument("--grids", nargs="+", type=int, default=[3, 5, 7])
    options = args.parse_args()
    with open(options.output, "w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(["activation", "param", "n", "b_slow", "b_fast", "c"])
        for name, p in ACTIVATIONS:
            for n in options.grids:
                v = modes(n, name, p)
                if name in ("relu", "relu2", "gelu"):
                    # Independent integration of the closed kernel on the full circle.
                    angles = np.arccos(np.clip(np.cos(2 * np.pi * np.arange(n) / n), -1, 1))
                    grid = np.asarray(angular_pair(angles, name)).mean(axis=1)
                    pop = np.array([quad(lambda t: angular_pair(t, name)[k] / np.pi,
                                         0, np.pi, epsabs=2e-14)[0] for k in range(2)])
                    check = Modes(*pop, *(grid - pop))
                    np.testing.assert_allclose(v, check, rtol=1e-11, atol=2e-15)
                writer.writerow([name, p, n, v.weight(0.5), v.weight(2), v.slope(n)])


if __name__ == "__main__":
    main()
