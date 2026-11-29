"""Summarize finite-sample paired training motion under mirrored initialization."""

import argparse
import csv
from collections import defaultdict

import numpy as np


def save(path, rows):
    with open(path, "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--input", default="results/activation-flow-mirrored.csv")
    p.add_argument("--prefix", default="results/activation-flow-mirrored")
    args = p.parse_args()
    data = defaultdict(lambda: defaultdict(dict))
    with open(args.input) as f:
        for r in csv.DictReader(f):
            if r["initialization"] != "antisymmetric":
                raise ValueError("mixed initializations")
            k = (r["activation"], float(r["param"]), int(r["n"]))
            seed, m = int(r["seed"]), int(r["m"])
            if m in data[k][seed]:
                raise ValueError("duplicate observation")
            data[k][seed][m] = (
                float(r["motion"]),
                float(r["projected_motion"]),
                float(r["mean_slow"]) - float(r["static_slow"]),
                float(r["mean_fast"]) - float(r["static_fast"]),
            )
    widths = np.array([512, 2048, 8192, 32768, 131072, 524288])
    sums = []
    fits = []
    for (a, b, n), group in sorted(data.items()):
        seeds = sorted(group)
        values = np.array([[group[s][m] for m in widths] for s in seeds])
        v, corrected, slow, fast = values.transpose(2, 0, 1)
        ix = np.random.default_rng(712393).integers(len(seeds), size=(4096, len(seeds)))
        mean_abs = np.abs(v).mean(axis=0)
        signs = v.mean(axis=0)
        boot_abs = np.abs(v[ix]).mean(axis=1)
        boot_signed = v[ix].mean(axis=1)
        alp, aup = np.quantile(boot_abs, [0.025, 0.975], axis=0)
        slp, sup = np.quantile(boot_signed, [0.025, 0.975], axis=0)
        base = dict(activation=a, param=b, n=n, seeds=len(seeds))
        for j, m in enumerate(widths):
            sums.append(
                dict(
                    **base,
                    m=m,
                    signed_motion=signs[j],
                    signed_lo=slp[j],
                    signed_hi=sup[j],
                    mean_abs_motion=mean_abs[j],
                    abs_lo=alp[j],
                    abs_hi=aup[j],
                    scaled_slow=n * n * slow[:, j].mean(),
                    scaled_fast=n * n * fast[:, j].mean(),
                    max_abs_projection_correction=np.max(
                        np.abs(v[:, j] - corrected[:, j])
                    ),
                )
            )
        fit = dict(**base)
        for label, start in (("full", 0), ("wide", 2)):
            w = np.log(widths[start:])
            w -= w.mean()
            alpha = -np.log(mean_abs[start:]) @ w / (w @ w)
            draws = -np.log(boot_abs[:, start:]) @ w / (w @ w)
            lo, hi = np.quantile(draws, [0.025, 0.975])
            fit.update({f"alpha_{label}": alpha, f"lo_{label}": lo, f"hi_{label}": hi})
        fits.append(fit)
    save(args.prefix + "-summary.csv", sums)
    save(args.prefix + "-fits.csv", fits)


if __name__ == "__main__":
    main()
