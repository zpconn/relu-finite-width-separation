"""Compare the production schedule with refinement and report finite-H effects."""

import argparse
import csv
from collections import defaultdict
from pathlib import Path

import numpy as np


def rows(path):
    with path.open() as f:
        yield from csv.DictReader(f)


def key(row):
    return tuple(row[c] for c in ("n", "m", "seed", "activation", "param"))


def write(path, records):
    with path.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=records[0])
        writer.writeheader()
        writer.writerows(records)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--production", type=Path, nargs="+", required=True)
    cli.add_argument("--refinement", type=Path, required=True)
    cli.add_argument("--output-dir", type=Path, required=True)
    args = cli.parse_args()
    base = {}
    horizon = defaultdict(list)
    changes = defaultdict(list)
    for path in args.production:
        for row in rows(path):
            if key(row) in base:
                raise ValueError("duplicate production row")
            base[key(row)] = row
            n = int(row["n"])
            flow_d = float(row["D"])
            horizon_d = n * n * (float(row["mean_H_slow"]) - float(row["mean_H_fast"]))
            x = float(row["X"])
            changes[n, row["activation"], row["param"], int(row["m"])].append(
                (int(row["seed"]), x * (horizon_d - flow_d), x * x)
            )
            actual = any(
                float(row["time_" + label]) >= float(row["H_" + label])
                for label in ("slow", "fast")
            )
            horizon[n, row["activation"], row["param"]].append(
                (
                    actual,
                    max(float(row["rms_H_slow"]), float(row["rms_H_fast"])),
                    abs(flow_d - horizon_d),
                    int(row["seed"]),
                    int(row["m"]),
                )
            )
    records = []
    for (n, a, b), data in sorted(horizon.items()):
        worst = max(data, key=lambda x: x[2])
        records.append(
            dict(
                n=n,
                activation=a,
                param=b,
                cases=len(data),
                reaches_H=sum(row[0] for row in data),
                largest_rms_at_H_or_stop=max(row[1] for row in data),
                max_abs_D_change_vs_H=worst[2],
                max_change_seed=worst[3],
                max_change_width=worst[4],
            )
        )
    write(args.output_dir / "activation-flow-horizon-summary.csv", records)
    records = []
    for (n, a, b, m), points in sorted(changes.items()):
        points.sort()
        data = np.array(points)[:, 1:]
        # Reusing the bootstrap stream for every width pairs shared seed IDs.
        idx = np.random.default_rng(301427).integers(len(data), size=(4096, len(data)))
        totals = data[idx].sum(axis=1)
        boot = totals[:, 0] / totals[:, 1]
        lo, hi = np.quantile(boot, [0.025, 0.975])
        numerator, denominator = data.sum(axis=0)
        records.append(
            dict(
                n=n,
                activation=a,
                param=b,
                m=m,
                seeds=len(data),
                beta_H_minus_beta_interp=numerator / denominator,
                lo=lo,
                hi=hi,
            )
        )
    write(args.output_dir / "activation-flow-horizon-slopes.csv", records)
    records = []
    for fine in rows(args.refinement):
        coarse = base[key(fine)]
        shift = float(coarse["D"]) - float(coarse["D_static"])
        change = float(fine["D"]) - float(coarse["D"])
        records.append(
            dict(
                n=fine["n"],
                m=fine["m"],
                seed=fine["seed"],
                activation=fine["activation"],
                param=fine["param"],
                coarse_D=float(coarse["D"]),
                fine_D=float(fine["D"]),
                fine_minus_coarse=change,
                coarse_dynamic_shift=shift,
                change_over_abs_motion=change / abs(shift) if shift else np.nan,
            )
        )
    write(args.output_dir / "activation-flow-refinement-summary.csv", records)


if __name__ == "__main__":
    main()
