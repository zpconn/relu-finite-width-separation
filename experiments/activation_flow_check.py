"""Independent endpoint reference for smooth finite networks.

Uses SciPy DOP853 on the complete parameter vector with (a,w) coordinates.
"""

import argparse
import csv
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import expit, ndtr

from activation_flow import radial_mean


def endpoint(n, m, seed, activation, param, tau, time):
    rng = np.random.default_rng(np.random.SeedSequence([229731, seed, 0]))
    p0 = rng.standard_normal((m, 3))
    theta = np.arange(n) * 2 * np.pi / n
    x = np.column_stack((np.cos(theta), np.sin(theta)))
    y = 1 + x[:, 0]
    scale = np.sqrt(m)

    def rhs(t, v):
        p = v.reshape(m, 3)
        z = p[:, 1:] @ x.T
        if activation == "softplus":
            h, dh = np.logaddexp(0, param * z) / param, expit(param * z)
        elif activation == "gelu":
            cdf = ndtr(z)
            h, dh = z * cdf, cdf + z * np.exp(-z * z / 2) / np.sqrt(2 * np.pi)
        elif activation == "relu2":
            h, dh = np.maximum(z, 0) ** 2, 2 * np.maximum(z, 0)
        else:
            raise ValueError(activation)
        g = (y - h.T @ p[:, 0] / scale) / (n * scale)
        return np.column_stack((h @ g, tau * p[:, :1] * (dh * g) @ x)).ravel()

    sol = solve_ivp(
        rhs,
        (0, time),
        p0.ravel(),
        method="DOP853",
        rtol=1e-11,
        atol=2e-13,
        t_eval=[time],
    )
    if not sol.success:
        raise RuntimeError(sol.message)
    p = sol.y[:, -1].reshape(m, 3)
    f, _ = radial_mean(np.linalg.norm(p[:, 1:], axis=1), activation, param)
    return p[:, 0] @ f / scale, sol.nfev


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--pilot", type=Path, required=True)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    with args.pilot.open() as f, args.output.open("x", newline="") as out:
        writer = None
        for row in csv.DictReader(f):
            n, m, seed = (int(row[key]) for key in ("n", "m", "seed"))
            if n != 3 or m != 512 or seed != 0:
                continue
            a, b = row["activation"], float(row["param"])
            for label, tau in (("slow", 0.5), ("fast", 2)):
                t = float(row["time_" + label])
                q, calls = endpoint(n, m, seed, a, b, tau, t)
                item = dict(
                    n=n,
                    m=m,
                    seed=seed,
                    activation=a,
                    param=b,
                    tau=tau,
                    t=t,
                    evaluations=calls,
                    population_dop853=q,
                    population_etd4=float(row["mean_" + label]),
                    scaled_error=n * n * (float(row["mean_" + label]) - q),
                )
                if writer is None:
                    writer = csv.DictWriter(out, fieldnames=item)
                    writer.writeheader()
                writer.writerow(item)


if __name__ == "__main__":
    main()
