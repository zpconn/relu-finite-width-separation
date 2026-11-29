"""Compare iid Gaussian transport quadrature, randomized cubature and trained endpoints."""

import argparse
import csv
from pathlib import Path

from predecessor_path import predecessor_checkout

import numpy as np
from scipy.stats import t

from gaussian_kink import geometry


def load(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def save(path, rows):
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def index(path):
    rows = load(path)
    out = {(int(r["n"]), int(r["scramble"]), int(r["log_size"])): r for r in rows}
    if len(out) != len(rows) or any(int(r["conflict_steps"]) != 0 for r in rows):
        raise ValueError(f"duplicate or ambiguous Gaussian data in {path}")
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--release", type=Path)
    p.add_argument("--results", default=Path("results"), type=Path)
    args = p.parse_args()
    args.release = predecessor_checkout(args.release)
    d = args.results
    main = index(d / "gaussian-kink-iid-refined.csv")
    coarse = index(d / "gaussian-kink-iid.csv")
    fine = index(d / "gaussian-kink-time-check.csv")
    tails = index(d / "gaussian-kink-tail-check.csv")
    raw = load(args.release / "layer-rates/width-runs.csv")
    old = {(int(r["n"]), int(r["m"]), int(r["seed"])): r for r in raw}
    summary, comp = [], []
    for n, ns in ((3, 200), (5, 128), (7, 96), (9, 64), (11, 48)):
        columns = {}
        for k in ("slow", "unit", "fast", "kappa"):
            values = np.array([float(main[n, seed, 12][k]) for seed in range(16)])
            columns[k] = values.mean()
            columns[k + "_rqmc_half95"] = t.ppf(0.975, 15) * values.std(ddof=1) / 4

        def change(first, second, lev1, lev2, reps):
            return np.array(
                [
                    float(first[n, s, lev1]["kappa"]) - float(second[n, s, lev2]["kappa"])
                    for s in range(reps)
                ]
            )

        summary.append(
            dict(
                n=n,
                **columns,
                qmc_change_10_to_12=change(main, main, 12, 10, 16).mean(),
                time_change_035_to_0175=change(main, coarse, 8, 8, 16).mean(),
                time_change_0175_to_00875=change(fine, main, 8, 8, 4).mean(),
                max_abs_tail_change=max(abs(change(tails, fine, 8, 8, 4))),
                kappa_per_n=columns["kappa"] / n,
            )
        )
        samples = np.random.default_rng(723492).integers(ns, size=(4096, ns))
        for m in (512, 2048, 8192, 32768, 131072, 524288):
            rr = [old[n, m, s] for s in range(ns)]

            def col(k):
                return np.array([float(r[k]) for r in rr])

            x, q0, c = col("X"), col("q0"), col("c")[0]
            for k, tau in (("slow", 0.5), ("fast", 2), ("kappa", None)):
                if k == "kappa":
                    contrast = c * x - col("D")
                else:
                    b = geometry(n, tau)[1]
                    contrast = n * n * (col("mean_" + k) - q0 - b * x)
                num = x * contrast
                den = x * x
                estimate = num.sum() / den.sum()
                boot = num[samples].sum(axis=1) / den[samples].sum(axis=1)
                lo, hi = np.quantile(boot, [0.025, 0.975])
                pred = columns[k] / np.sqrt(m)
                comp.append(
                    dict(
                        n=n,
                        m=m,
                        component=k,
                        samples=ns,
                        empirical=estimate,
                        low95=lo,
                        high95=hi,
                        model=pred,
                        model_minus_empirical=pred - estimate,
                        within=int(lo <= pred <= hi),
                    )
                )
    save(d / "gaussian-kink-summary.csv", summary)
    save(d / "gaussian-kink-comparison.csv", comp)


if __name__ == "__main__":
    main()
