"""Softplus(beta=20) experiment around m=400. Assesses signed local decay."""

import argparse
import csv
from collections import defaultdict
from pathlib import Path

import numpy as np

from control_sweep import task

WIDTHS = (64, 128, 256, 384, 512, 2048)
FIELDS = (
    "activation",
    "param",
    "n",
    "m",
    "seed",
    "X",
    "C",
    "D_static",
    "c",
    "EX2",
    "static_score",
)


def anchors(count, output):
    with output.open("x", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(FIELDS)
        for seed in range(count):
            for n in (3, 5, 7):
                for m in WIDTHS:
                    writer.writerow(task(("softplus", 20, n, m, seed)))


def read(files, fields):
    result = defaultdict(dict)
    for path in files:
        with path.open() as f:
            for r in csv.DictReader(f):
                if (
                    r["activation"] != "softplus"
                    or float(r["param"]) != 20
                    or int(r["m"]) not in WIDTHS
                ):
                    continue
                k = int(r["n"]), int(r["seed"])
                m = int(r["m"])
                if m in result[k]:
                    raise ValueError(f"duplicate row {k} {m}")
                result[k][m] = [float(r[c]) for c in fields]
    return result


def summary(flow, anchor, path):
    data = read(flow, ("X", "D", "D_static"))
    static = read([anchor], ("EX2", "static_score"))
    rng = np.random.default_rng(902715)
    records = []
    comparisons = []
    for n in (3, 5, 7):
        ds = sorted(s for i, s in data if i == n)
        hs = sorted(s for i, s in static if i == n)
        if set(ds) - set(hs):
            raise ValueError("expected all production seeds to have static controls")

        def extract(src, seeds):
            return np.array([[src[n, s][m] for m in WIDTHS] for s in seeds])

        ex2, score = extract(static, hs).transpose(2, 0, 1)
        x, d, d0 = extract(data, ds).transpose(2, 0, 1)
        dynamic = x * (d0 - d) / ex2[0]
        stat = score.mean(axis=0)
        estimate = dynamic.mean(axis=0) + stat
        boot = np.zeros((4096, len(WIDTHS)))
        for ids in (ds, sorted(set(hs) - set(ds))):
            if not ids:
                continue
            vals = score[[hs.index(s) for s in ids]] / len(hs)
            if ids == ds:
                vals = vals + dynamic / len(ds)
            boot += vals[rng.integers(len(vals), size=(4096, len(vals)))].sum(axis=1)
        lo, hi = np.quantile(boot, [0.025, 0.975], axis=0)
        # Compare signed-positive decays below and above beta^2 = 400.
        # The two log-spaced endpoint windows each span a factor of four.
        use = [0, 2, 4, 5]
        positive = np.all(boot[:, use] > 0, axis=1)
        stats = dict(
            n=n,
            flow_seeds=len(ds),
            anchor_seeds=len(hs),
            positive_boot_fraction=positive.mean(),
            low_alpha="",
            high_alpha="",
            high_minus_low="",
            change_lo="",
            change_hi="",
        )
        if np.all(lo[use] > 0) and positive.mean() > 0.975:
            low = np.log(estimate[0] / estimate[2]) / np.log(4)
            high = np.log(estimate[4] / estimate[5]) / np.log(4)
            joint = boot[positive]
            delta = (
                np.log(joint[:, 4] / joint[:, 5]) - np.log(joint[:, 0] / joint[:, 2])
            ) / np.log(4)
            stats.update(
                low_alpha=low,
                high_alpha=high,
                high_minus_low=high - low,
                change_lo=np.quantile(delta, 0.025),
                change_hi=np.quantile(delta, 0.975),
            )
        comparisons.append(stats)
        for j, m in enumerate(WIDTHS):
            row = dict(
                n=n,
                m=m,
                flow_seeds=len(ds),
                static_seeds=len(hs),
                shortfall=estimate[j],
                lo=lo[j],
                hi=hi[j],
                dynamic=dynamic[:, j].mean(),
                static=stat[j],
                prev_m="",
                alpha="",
                alpha_lo="",
                alpha_hi="",
            )
            if j and lo[j] > 0 and lo[j - 1] > 0:
                valid = (boot[:, j - 1] > 0) & (boot[:, j] > 0)
                denom = np.log(m / WIDTHS[j - 1])
                alpha = np.log(boot[valid, j - 1] / boot[valid, j]) / denom
                if valid.mean() > 0.975:
                    row.update(
                        prev_m=WIDTHS[j - 1],
                        alpha=np.log(estimate[j - 1] / estimate[j]) / denom,
                        alpha_lo=np.quantile(alpha, 0.025),
                        alpha_hi=np.quantile(alpha, 0.975),
                    )
            records.append(row)
    with path.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=records[0])
        writer.writeheader()
        writer.writerows(records)
    comparison_name = path.stem + "-comparison.csv"
    with path.with_name(comparison_name).open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=comparisons[0])
        writer.writeheader()
        writer.writerows(comparisons)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="command", required=True)
    a = sub.add_parser("anchor")
    a.add_argument("--seeds", type=int, default=256)
    a.add_argument("--output", type=Path, required=True)
    s = sub.add_parser("summary")
    s.add_argument("flow", nargs="+", type=Path)
    s.add_argument("--anchor", type=Path, required=True)
    s.add_argument("--output", type=Path, required=True)
    opts = p.parse_args()
    if opts.command == "anchor":
        anchors(opts.seeds, opts.output)
    else:
        summary(opts.flow, opts.anchor, opts.output)
