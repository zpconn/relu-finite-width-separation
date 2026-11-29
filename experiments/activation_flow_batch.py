"""Batched independent copies of the same full-network ETDRK4 step.

Batch axes index seed/rate; each batch member has an independent residual,
Jacobian, Gram eigensystem and stopping time.
"""

import argparse
import csv
import math
from pathlib import Path

import numpy as np
import torch

from activation_flow import (
    WIDTHS,
    activation_pair,
    initial_parameters,
    etd4_stages,
    radial_mean,
    run as run_single,
    select_series,
)

COUNTS = {3: 200, 5: 128, 7: 96}
ORDER = (("softplus", 2), ("gelu", 0), ("softplus", 5), ("softplus", 20), ("relu2", 0))


def mvec(matrix, vector):
    return torch.bmm(matrix, vector.unsqueeze(2)).squeeze(2)


def rowvec(vector, matrix):
    return torch.bmm(vector.unsqueeze(1), matrix).squeeze(1)


class Batch:
    def __init__(self, n, m, a, b, device):
        self.n, self.m, self.name, self.param = n, m, a, b
        self.scale = math.sqrt(m)
        t = np.arange(n) * 2 * np.pi / n
        xy = torch.as_tensor(np.stack([np.cos(t), np.sin(t)]), device=device)
        self.x, self.y = xy[:, :, None]
        self.target = 1 + xy[0]
        self.device = device

    def field(self, p, stau, need_jac):
        a, wx, wy = p.view(len(p), 3, -1).unbind(1)
        z = stau[:, None, None] * (wx[:, None] * self.x + wy[:, None] * self.y)
        h, der = activation_pair(z, self.name, self.param)
        d = stau[:, None, None] * a[:, None] * der
        r = mvec(h, a) / self.scale - self.target
        v = -r / (self.n * self.scale)
        f = torch.cat(
            [rowvec(v, h), rowvec(v * self.x.T, d), rowvec(v * self.y.T, d)], dim=1
        )
        if need_jac:
            return r, f, torch.cat([h, self.x * d, self.y * d], dim=2) / self.scale
        return f

    def population(self, raw, stau, jac=False):
        # Jacobi-gradient in normalized hidden coordinates.
        a, wx, wy = raw.reshape(len(raw), 3, -1).transpose(1, 0, 2)
        r = stau[:, None] * np.hypot(wx, wy)
        f, d = radial_mean(r, self.name, self.param)
        value = np.einsum("bm,bm->b", f, a) / self.scale
        if jac:
            fac = stau[:, None] ** 2 * a * d / np.where(r > 0, r, 1.0)
            grad = np.concatenate([f, fac * wx, fac * wy], axis=1) / self.scale
            return value, torch.as_tensor(grad, device=self.device)
        return value

    def step(self, p, stau, f0, jac, h):
        gram = torch.bmm(jac, jac.transpose(1, 2)) / self.n
        ev, u = np.linalg.eigh(gram.cpu().numpy())
        if np.any(ev <= 0):
            raise ArithmeticError("singular empirical tangent kernel")
        v = u.transpose(0, 2, 1) / np.sqrt(self.n * ev[:, :, None])
        basis = torch.bmm(torch.as_tensor(v, device=p.device), jac)
        eig = torch.as_tensor(ev, device=p.device)

        def apply(at0, values, v):
            coeff = torch.as_tensor(values - at0, device=p.device)
            return at0 * v + rowvec(coeff * mvec(basis, v), basis)

        def rem(v):
            return self.field(p + v, stau, False) + rowvec(eig * mvec(basis, v), basis)

        return etd4_stages(p, f0, h, -h * ev, apply, rem)


def run(n, m, seeds, name, param, device, mirrored=False, reverse=False):
    model = Batch(n, m, name, param, device)
    step, growth = 0.25, 0.25
    tol = 5e-13 if mirrored else 1e-10
    horizon = math.ceil(2 * np.pi**2 * n * n * np.log(2 * np.sqrt(12) * n**3.5))
    tau = np.tile([0.5, 2.0], len(seeds))
    roots = np.sqrt(tau)
    coords = np.empty((len(tau), 3, m))
    rows = []
    for j, seed in enumerate(seeds):
        init = initial_parameters(m, seed, mirrored, reverse)
        coords[2 * j : 2 * j + 2] = init.T
        rows.append(
            dict(
                n=n,
                m=m,
                seed=seed,
                activation=name,
                param=param,
                method="etd4",
                step=step,
                growth=growth,
                tol=tol,
            )
        )
    coords[:, 1:] /= roots[:, None, None]
    stau = torch.as_tensor(roots, device=device)
    raw = coords.reshape(len(tau), -1)
    p = torch.as_tensor(raw, device=device)
    r, f, jac = model.field(p, stau, True)
    q0, qjac = model.population(raw, roots, True)
    gram = torch.bmm(jac, jac.transpose(1, 2))
    corr = torch.linalg.solve(gram, r.unsqueeze(2))
    response = mvec(jac, qjac)
    static = q0 - torch.bmm(response.unsqueeze(1), corr).cpu().numpy().ravel()
    x = -r.mean(dim=1).cpu().numpy()
    if mirrored:
        if np.max(abs(x - 1)) > 2e-12 or np.max(abs(q0)) > 2e-12:
            raise ArithmeticError("mirrored initialization failed cancellation check")
        p_static = (
            torch.linalg.solve(gram, response.unsqueeze(2)).squeeze(2).cpu().numpy()
        )
    ids = np.arange(len(tau))
    for k in ids:
        row = rows[k // 2]
        label = ("slow", "fast")[k % 2]
        row["q0"], row["X"] = q0[k], x[k]
        row["static_" + label] = static[k]
    del qjac, response, gram, corr, raw, coords
    t = 0.0
    for iteration in range(1000):
        rms = r.square().mean(dim=1).sqrt().cpu().numpy()
        if not np.isfinite(rms).all():
            raise ArithmeticError(
                f"non-finite residual in {name} {param} {n} {m} {seeds}"
            )
        done = rms < tol
        if done.any() or t == horizon:
            observe = np.ones(len(ids), dtype=bool) if t == horizon else done
            get = torch.as_tensor(np.flatnonzero(observe), device=device)
            obs = model.population(p[get].cpu().numpy(), roots[ids[observe]])
            for local, q in zip(np.flatnonzero(observe), obs):
                k = ids[local]
                row, label = rows[k // 2], ("slow", "fast")[k % 2]
                if t <= horizon:
                    row.update(
                        {
                            f"H_{label}": horizon,
                            f"mean_H_{label}": q,
                            f"rms_H_{label}": rms[local],
                        }
                    )
                if done[local]:
                    if mirrored:
                        row["residual_projection_" + label] = float(
                            p_static[k] @ r[local].cpu().numpy()
                        )
                    row.update(
                        {
                            f"mean_{label}": q,
                            f"rms_{label}": rms[local],
                            f"time_{label}": t,
                            f"updates_{label}": iteration,
                        }
                    )
            if done.all():
                break
            if done.any():
                keep = torch.as_tensor(np.flatnonzero(~done), device=device)
                p, stau, f, jac = p[keep], stau[keep], f[keep], jac[keep]
                ids = ids[~done]
        h = step + growth * t
        if t < horizon:
            h = min(h, horizon - t)
        p = model.step(p, stau, f, jac, h)
        t += h
        r, f, jac = model.field(p, stau, True)
    else:
        raise ArithmeticError("failed to interpolate")
    for row in rows:
        row["D"] = n * n * (row["mean_slow"] - row["mean_fast"])
        row["D_static"] = n * n * (row["static_slow"] - row["static_fast"])
        if mirrored:
            row["initialization"] = "antisymmetric"
            row["motion"] = row["D"] - row["D_static"]
            row["abs_motion"] = abs(row["motion"])
            row["projected_motion"] = row["motion"] - n * n * (
                row["residual_projection_slow"] - row["residual_projection_fast"]
            )
        if reverse:
            row["initialization"] = "iid_readout_reversed"
    return rows


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output", required=True, type=Path)
    cli.add_argument("--mirrored", action="store_true")
    cli.add_argument("--reverse-readout", action="store_true")
    cli.add_argument("--device", default="cuda", choices=["cpu", "cuda"])
    cli.add_argument("--start-seed", type=int, default=32)
    cli.add_argument(
        "--stop-seed", type=int, help="override all grid counts (exclusive)"
    )
    cli.add_argument("--widths", nargs="+", type=int, default=WIDTHS)
    cli.add_argument("--grids", nargs="+", type=int, default=list(COUNTS))
    cli.add_argument(
        "--batch-through",
        type=int,
        default=8192,
        help="use the single-copy implementation above this width",
    )
    cli.add_argument(
        "--batch", type=int, default=32, help="max seed families in a scheduling block"
    )
    cli.add_argument(
        "--elements",
        type=int,
        default=4500000,
        help="bound on seed-count times width times grid",
    )
    cli.add_argument("--activation", nargs="+", default=[f"{a},{b}" for a, b in ORDER])
    cli.add_argument(
        "--series", nargs="+", help="restrict to listed activation,param,N triples"
    )
    args = cli.parse_args()
    torch.set_num_threads(1)
    with args.output.open("x", newline="") as f:
        writer = None
        for a, b, n in select_series(args.activation, args.grids, args.series):
            stop = args.stop_seed if args.stop_seed is not None else COUNTS[n]
            for first in range(args.start_seed, stop, args.batch):
                last = min(first + args.batch, stop)
                for m in args.widths:
                    size = max(1, min(last - first, args.elements // (n * m)))
                    for j in range(first, last, size):
                        seeds = range(j, min(last, j + size))
                        if m <= args.batch_through:
                            rows = run(
                                n,
                                m,
                                seeds,
                                a,
                                b,
                                args.device,
                                args.mirrored,
                                args.reverse_readout,
                            )
                        else:
                            rows = [
                                run_single(
                                    n,
                                    m,
                                    seed,
                                    a,
                                    b,
                                    "etd4",
                                    0.25,
                                    0.25,
                                    5e-13 if args.mirrored else 1e-10,
                                    args.device,
                                    args.mirrored,
                                    args.reverse_readout,
                                )
                                for seed in seeds
                            ]
                        if writer is None:
                            writer = csv.DictWriter(f, fieldnames=list(rows[0]))
                            writer.writeheader()
                        writer.writerows(rows)
                        f.flush()


if __name__ == "__main__":
    main()
