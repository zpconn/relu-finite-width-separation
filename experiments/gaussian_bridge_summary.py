"""Summarize Fourier ablations, first-contact observations and sign-paired Softplus suppression."""

import argparse
import csv
import math
from pathlib import Path

import numpy as np
from scipy.stats import t

from gaussian_bridge import GRIDS, LAWS


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def write(path, rows):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def interval(values):
    v = np.asarray(values)
    half = t.ppf(0.975, len(v) - 1) * v.std(ddof=1) / np.sqrt(len(v))
    return v.mean(), v.mean() - half, v.mean() + half


def summarize(results, new):
    raw = {
        (int(r["n"]), r["law"], int(r["level"]), int(r["scramble"])): r
        for r in read(new / "gaussian-bridge.csv")
    }
    finer = {
        (int(r["n"]), r["law"], int(r["scramble"])): r
        for r in read(new / "gaussian-bridge-refined.csv")
    }
    model = {int(r["n"]): float(r["kappa"]) for r in read(results / "gaussian-kink-summary.csv")}
    empir = {
        int(r["n"]): r for r in read(results / "initialization-comparison.csv") if int(r["m"]) == 524288
    }
    mirror = {
        (int(r["n"]), float(r["tau"])): float(r["single"])
        for r in read(results / "kink_projection.csv")
        if r["target"] == "1+cos"
    }
    rows = []
    for n in GRIDS:

        def sample(law, field, level=12):
            return np.array([float(raw[n, law, level, s][field]) for s in range(8)])

        k0, dc, ac, first, both = (sample(name, "kappa") for name in LAWS)
        total = both - k0
        dc_part = (dc - k0 + both - ac) / 2
        ac_part = total - dc_part
        data = dict(
            n=n,
            mirrored=mirror[n, 2.0] - mirror[n, 0.5],
            gaussian=model[n],
            empirical_gap=float(empir[n]["scaled_difference"]),
            empirical_lo=float(empir[n]["scaled_lo"]),
            empirical_hi=float(empir[n]["scaled_hi"]),
        )
        for label, values in (
            ("dc_only", dc),
            ("ac_only", ac),
            ("dc_first", first),
            ("full", both),
            ("lift", total),
            ("interaction", both - dc - ac + k0),
            ("dc_contribution", dc_part),
            ("ac_contribution", ac_part),
            ("ac_fraction", ac_part / total),
            ("weight_effect", both - sample("full", "unweighted")),
            ("harmonics_above_first", both - first),
        ):
            data[label], data[label + "_lo"], data[label + "_hi"] = interval(values)
        for tau in ("slow", "fast"):
            key = tau + "_contacts"
            data[key + "_mirror"] = sample("mirrored", key).mean()
            data[key + "_full"], data[key + "_lo"], data[key + "_hi"] = interval(sample("full", key))
            data[key + "_ratio"] = data[key + "_full"] / data[key + "_mirror"]
        data["max_mesh_change"] = max(
            abs(
                np.mean(
                    [
                        float(finer[n, law, s]["kappa"]) - float(raw[n, law, 8, s]["kappa"])
                        for s in range(4)
                    ]
                )
            )
            for law in LAWS
        )
        data["max_doubling_change"] = max(
            abs(sample(law, "kappa", 12).mean() - sample(law, "kappa", 10).mean()) for law in LAWS
        )
        data["max_pin_change"] = max(abs(sample(law, "pinning_change").mean()) for law in LAWS)
        rows.append(data)
    write(new / "gaussian-bridge-summary.csv", rows)


def contact_summary(results, new):
    data = {
        (int(r["n"]), int(r["m"]), int(r["seed"]), float(r["h"]), r["law"], float(r["tau"])): r
        for r in read(new / "gaussian-bridge-contacts.csv")
    }
    for r in read(results / "1d/antisymmetric_runs.csv"):
        n, m, tau = int(r["n"]), int(r["m"]), float(r["tau"])
        if n in GRIDS and m in (131072, 524288) and tau in (0.5, 2.0) and r["target"] == "1+cos":
            data[n, m, int(r["seed"]), 0.25, "mirrored", tau] = {
                "scaled_contacts": int(r["ever_flipped_faces"]) / math.sqrt(m)
            }
    rows = []
    for n in GRIDS:
        for m, h, count in ((131072, 0.25, 24), (524288, 0.25, 24), (524288, 0.0625, 4)):
            for tau in (0.5, 2.0):

                def vals(law, field):
                    return np.array([float(data[n, m, s, h, law, tau][field]) for s in range(count)])

                a, b = vals("mirrored", "scaled_contacts"), vals("full", "scaled_contacts")
                pred = vals("full", "conditional_contacts")
                diff, lo, hi = interval(b - a)
                error, elo, ehi = interval(b - pred)
                rows.append(
                    dict(
                        n=n,
                        m=m,
                        h=h,
                        tau=tau,
                        seeds=count,
                        mirror_mean=a.mean(),
                        gaussian_mean=b.mean(),
                        ratio=b.mean() / a.mean(),
                        gap=diff,
                        gap_lo=lo,
                        gap_hi=hi,
                        conditional_mean=pred.mean(),
                        conditional_error=error,
                        conditional_lo=elo,
                        conditional_hi=ehi,
                        conditional_correlation=np.corrcoef(b, pred)[0, 1],
                    )
                )
    write(new / "gaussian-bridge-contact-summary.csv", rows)


def softplus(results, new):
    signed = {
        int(r["n"]): r
        for r in read(results / "gaussian-paired-cells.csv")
        if int(r["m"]) == 524288 and r["method"] == "antithetic"
    }
    rows = []
    for r in read(results / "gaussian-paired-contrasts.csv"):
        if (r["method"], int(r["min_width"]), int(r["max_width"])) != ("antithetic", 512, 524288):
            continue
        n = int(r["n"])
        lo, hi = float(r["ratio_lo"]), float(r["ratio_hi"])
        hlo, hhi = float(signed[n]["root_lo"]), float(signed[n]["root_hi"])
        rows.append(
            dict(
                n=n,
                benchmark=1 / 32,
                ratio=float(r["envelope_ratio"]),
                ratio_lo=lo,
                ratio_hi=hi,
                benchmark_in_interval=int(lo <= 1 / 32 <= hi),
                signed_widest=float(signed[n]["root_S"]),
                signed_lo=hlo,
                signed_hi=hhi,
                zero_in_signed_interval=int(hlo <= 0 <= hhi),
            )
        )
    write(new / "gaussian-bridge-softplus.csv", rows)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--original", type=Path, default=Path("results"))
    p.add_argument("--new", type=Path, default=Path("results-next"))
    options = p.parse_args()
    summarize(options.original, options.new)
    contact_summary(options.original, options.new)
    softplus(options.original, options.new)
