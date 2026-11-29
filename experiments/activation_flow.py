"""Full-network smooth activation flow on the circle, in CPU or CUDA float64."""

import argparse
import csv
import math
from pathlib import Path

import numpy as np
from kernel_reference import radial_mean
import torch

TAUS = (0.5, 2.0)
WIDTHS = (512, 2048, 8192, 32768, 131072, 524288)
ACTIVATIONS = [
    ("softplus", 2),
    ("softplus", 5),
    ("softplus", 20),
    ("gelu", 0),
    ("relu2", 0),
]


def phi(z, order):
    """Scalar phi_k(z), stable even on numerically small eigenvalues."""
    z = np.asarray(z)
    small = np.abs(z) < 0.25
    out = np.empty_like(z)
    out[small] = np.polynomial.polynomial.polyval(
        z[small], [1 / math.factorial(j + order) for j in range(16)]
    )
    t = z[~small]
    v = np.expm1(t) / t
    for k in range(1, order):
        v = (v - 1 / math.factorial(k)) / t
    out[~small] = v
    return out


def activation_pair(z, activation, param):
    if activation == "softplus":
        val = torch.nn.functional.softplus(z, beta=param, threshold=36)
        der = torch.sigmoid(param * z)
    elif activation == "gelu":
        cdf = 0.5 * torch.erfc(-z / math.sqrt(2))
        val, der = z * cdf, cdf + z * torch.exp(-0.5 * z * z) / math.sqrt(2 * math.pi)
    elif activation == "relu2":
        h = z.clamp_min(0)
        val, der = h * h, 2 * h
    else:
        raise ValueError(activation)
    return val, der


class Network:
    """Coordinates (a, wx/sqrt(tau), wy/sqrt(tau)) make the flow Euclidean."""

    def __init__(self, n, m, tau, activation, param, device):
        self.m, self.n = m, n
        self.scale, self.stau = math.sqrt(m), math.sqrt(tau)
        self.activation, self.param = activation, param
        theta = np.arange(n) * 2 * np.pi / n
        x = torch.as_tensor(np.stack([np.cos(theta), np.sin(theta)]), device=device)
        self.grid, self.target = x, 1 + x[0]
        self.device = device

    def features(self, p):
        a, wx, wy = p.reshape(3, -1)
        x, y = self.grid[:, :, None]
        z = self.stau * (x * wx + y * wy)
        val, der = activation_pair(z, self.activation, self.param)
        return val, self.stau * a * der

    def rhs(self, p, jacobian=False):
        s, d = self.features(p)
        a = p[: self.m]
        residual = (s @ a) / self.scale - self.target
        v = -residual / (self.n * self.scale)
        x, y = self.grid
        vec = torch.cat((v @ s, (x * v) @ d, (y * v) @ d))
        if jacobian:
            j = torch.cat([s, x[:, None] * d, y[:, None] * d], dim=1) / self.scale
            return residual, vec, j
        return vec

    def population(self, p, gradient=False):
        a, wx, wy = p.reshape(3, -1).cpu().numpy()
        radius = self.stau * np.hypot(wx, wy)
        f, d = radial_mean(radius, self.activation, self.param)
        value = float(a @ f / self.scale)
        if gradient:
            factor = self.stau**2 * a * d / np.where(radius > 0, radius, 1.0)
            jac = np.concatenate((f, factor * wx, factor * wy)) / self.scale
            return value, torch.as_tensor(jac, device=self.device)
        return value


def etd4_step(net, p, f0, jac, h):
    """Cox–Matthews ETDRK4 applied to displacement from the current point.

    L = -J.T J/N has rank at most N. The nonlinear remainder F(p+d)-Ld
    uses the full finite network at each stage, including all gate changes.
    """
    eig, u = np.linalg.eigh((jac @ jac.T).cpu().numpy() / net.n)
    if eig[0] <= 0:
        raise ArithmeticError("empirical training Jacobian is rank deficient")
    basis = torch.as_tensor(u.T / np.sqrt(eig[:, None] * net.n), device=p.device) @ jac
    w = torch.as_tensor(eig, device=p.device)

    def rem(d):
        return net.rhs(p + d) + ((basis @ d) * w) @ basis

    def apply(f_at_zero, vals, vec):
        corr = torch.as_tensor(vals - f_at_zero, device=p.device)
        return f_at_zero * vec + (corr * (basis @ vec)) @ basis

    return etd4_stages(p, f0, h, -h * eig, apply, rem)


def etd4_stages(p, f0, h, z, apply, rem):
    phalf = phi(0.5 * z, 1)
    f1, f2, f3 = phi(z, 1), phi(z, 2), phi(z, 3)

    a = 0.5 * h * apply(1.0, phalf, f0)
    fa = rem(a)
    b = 0.5 * h * apply(1.0, phalf, fa)
    fb = rem(b)
    c = apply(1.0, np.exp(0.5 * z), a) + 0.5 * h * apply(1.0, phalf, 2 * fb - f0)
    fc = rem(c)
    return p + h * (
        apply(1 / 6, f1 - 3 * f2 + 4 * f3, f0)
        + 2 * apply(1 / 6, f2 - 2 * f3, fa + fb)
        + apply(1 / 6, 4 * f3 - f2, fc)
    )


def initial_parameters(m, seed, mirrored, reverse=False):
    draws = np.random.default_rng(np.random.SeedSequence([229731, seed, 0]))
    if mirrored:
        if m % 2:
            raise ValueError("mirrored initialization requires even width")
        half = draws.standard_normal((m // 2, 3))
        initial = np.vstack((half, half))
        initial[m // 2 :, 0] *= -1
    else:
        initial = draws.standard_normal((m, 3))
    if reverse:
        if mirrored:
            raise ValueError("readout-reversal diagnostic uses i.i.d. initial neurons")
        initial[:, 0] *= -1
    return initial


def run(
    n,
    m,
    seed,
    activation,
    param,
    method,
    step,
    growth,
    tol,
    device,
    mirrored=False,
    reverse=False,
):
    if n < 3 or n % 2 == 0 or m < 1 or step <= 0 or growth < 0 or tol <= 0:
        raise ValueError(
            "expected an odd grid, positive width, step and tolerance, and nonnegative growth"
        )
    if activation == "softplus" and param <= 0:
        raise ValueError("softplus beta must be positive")
    initial = initial_parameters(m, seed, mirrored, reverse)
    row = dict(
        n=n,
        m=m,
        seed=seed,
        activation=activation,
        param=param,
        method=method,
        step=step,
        growth=growth,
        tol=tol,
    )
    for label, tau in zip(("slow", "fast"), TAUS):
        net = Network(n, m, tau, activation, param, device)
        coords = initial.T.copy()
        coords[1:] /= math.sqrt(tau)
        p = torch.as_tensor(coords.ravel(), device=device)
        residual, f0, jac = net.rhs(p, True)
        q0, qjac = net.population(p, True)
        correction = torch.linalg.solve(jac @ jac.T, residual)
        cross = qjac @ jac.T
        row[f"static_{label}"] = q0 - float((cross @ correction).item())
        if mirrored:
            p_static = torch.linalg.solve(jac @ jac.T, cross)
        row["X"], row["q0"] = -float(residual.mean()), q0
        elapsed = 0.0
        horizon = math.ceil(2 * np.pi**2 * n * n * np.log(2 * np.sqrt(12) * n**3.5))
        mean_h = None
        rms_h = None
        for k in range(1000000):
            rms = float(residual.square().mean().sqrt())
            if not np.isfinite(rms) or elapsed > 1e8:
                raise ArithmeticError(f"flow failed: t={elapsed}, rms={rms}")
            if rms < tol:
                break
            if method == "heun":
                h = min(step, horizon - elapsed) if elapsed < horizon else step
                p = p + 0.5 * h * (f0 + net.rhs(p + h * f0))
            else:
                h = step + growth * elapsed
                if elapsed < horizon:
                    h = min(h, horizon - elapsed)
                p = etd4_step(net, p, f0, jac, h)
            elapsed += h
            residual, f0, jac = net.rhs(p, True)
            if elapsed == horizon:
                mean_h = net.population(p)
                rms_h = float(residual.square().mean().sqrt())
        else:
            raise ArithmeticError("maximum updates reached")
        endpoint = net.population(p)
        if mirrored:
            row[f"residual_projection_{label}"] = float(p_static @ residual)
        row.update(
            {
                f"mean_{label}": endpoint,
                f"H_{label}": horizon,
                f"mean_H_{label}": endpoint if mean_h is None else mean_h,
                f"rms_H_{label}": rms if rms_h is None else rms_h,
                f"rms_{label}": rms,
                f"time_{label}": elapsed,
                f"updates_{label}": k,
            }
        )
    row["D"] = n * n * (row["mean_slow"] - row["mean_fast"])
    row["D_static"] = n * n * (row["static_slow"] - row["static_fast"])
    if mirrored:
        if abs(row["X"] - 1) > 2e-12 or abs(row["q0"]) > 2e-12:
            raise ArithmeticError("mirrored initialization failed cancellation check")
        row["initialization"] = "antisymmetric"
        row["motion"] = row["D"] - row["D_static"]
        row["abs_motion"] = abs(row["motion"])
        row["projected_motion"] = row["motion"] - n * n * (
            row["residual_projection_slow"] - row["residual_projection_fast"]
        )
    if reverse:
        row["initialization"] = "iid_readout_reversed"
    return row


def select_series(tags, grids, requested):
    available = [
        (name, float(param), n)
        for name, param in (tag.split(",") for tag in tags)
        for n in grids
    ]
    if requested is None:
        return available
    selected = {
        (name, float(param), int(n))
        for name, param, n in (tag.split(",") for tag in requested)
    }
    if selected - set(available):
        raise ValueError(
            "Series selection references an unavailable activation or grid"
        )
    return [v for v in available if v in selected]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--widths", nargs="+", type=int, default=WIDTHS)
    p.add_argument("--grids", nargs="+", type=int, default=(3, 5, 7))
    p.add_argument("--seeds", type=int, default=1)
    p.add_argument("--start-seed", type=int, default=0)
    p.add_argument(
        "--activation", nargs="+", default=[f"{a},{b}" for a, b in ACTIVATIONS]
    )
    p.add_argument("--method", choices=("etd4", "heun"), default="etd4")
    p.add_argument("--step", type=float, default=0.25)
    p.add_argument("--growth", type=float, default=0.25)
    p.add_argument("--tol", type=float, default=1e-10)
    p.add_argument("--device", choices=("cpu", "cuda"), default="cpu")
    p.add_argument("--mirrored", action="store_true")
    p.add_argument("--reverse-readout", action="store_true")
    p.add_argument("--threads", type=int, default=1)
    p.add_argument(
        "--series", nargs="+", help="restrict to listed activation,param,N triples"
    )
    args = p.parse_args()
    torch.set_num_threads(args.threads)
    with args.output.open("x", newline="") as f:
        writer = None
        selected = set(select_series(args.activation, args.grids, args.series))
        for tag in args.activation:
            a, param = tag.split(",")
            b = float(param)
            for seed in range(args.start_seed, args.start_seed + args.seeds):
                for n in args.grids:
                    if (a, b, n) not in selected:
                        continue
                    for m in args.widths:
                        row = run(
                            n,
                            m,
                            seed,
                            a,
                            float(b),
                            args.method,
                            args.step,
                            args.growth,
                            args.tol,
                            args.device,
                            args.mirrored,
                            args.reverse_readout,
                        )
                        if writer is None:
                            writer = csv.DictWriter(f, fieldnames=list(row))
                            writer.writeheader()
                        writer.writerow(row)
                        f.flush()


if __name__ == "__main__":
    main()
