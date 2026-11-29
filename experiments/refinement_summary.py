"""Bootstrap adjacent exponents and their difference; preserve the design's dependence."""

import argparse
import csv
from pathlib import Path

import numpy as np

from refinement import COUNTS, DENOMINATORS, SUBSET, WIDTHS, key


def read(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))


def interval(values):
    # Index 0 holds the estimate on the actual sample.
    lo, hi = np.quantile(values[1:], [0.025, 0.975])
    return dict(estimate=values[0], low95=lo, high95=hi)


def estimate(shortfalls):
    slopes = -np.diff(np.log(shortfalls), axis=0) / np.log(4)
    return {
        **{f"shortfall_m{m}": s for m, s in zip(WIDTHS, shortfalls)},
        "alpha_previous": slopes[0],
        "alpha_final": slopes[1],
        "dip_final_minus_previous": slopes[1] - slopes[0],
    }


def summarize(records, legacy=False, count=None, static_records=None):
    static = (
        {}
        if static_records is None
        else {(int(r["n"]), int(r["m"]), int(r["seed"])): r for r in static_records}
    )
    rows = {}
    for r in records:
        k = key(r)
        if k[0] not in COUNTS or k[1] not in WIDTHS:
            continue
        if k in rows:
            raise ValueError(f"duplicate row {k}")
        rows[k] = r
    if count is None and not legacy:
        expected = {
            (n, m, seed, denom)
            for n, seeds in COUNTS.items()
            for m in WIDTHS
            for seed in range(seeds)
            for denom in (*DENOMINATORS, 128)
            if denom != 128 or seed < SUBSET
        }
        if rows.keys() != expected:
            raise ValueError(
                f"incomplete or unexpected refinement design: "
                f"{len(expected-rows.keys())} missing, {len(rows.keys()-expected)} extra"
            )
    if not legacy:
        for (n, m, seed, denom), r in rows.items():
            coarse = rows[n, m, seed, 4]
            vals = [float(r[k]) for k in ("X", "q0", "c")]
            np.testing.assert_allclose(
                vals, [float(coarse[k]) for k in ("X", "q0", "c")], rtol=0.0, atol=1e-13
            )
            d = n**2 * (float(r["mean_slow"]) - float(r["mean_fast"]))
            np.testing.assert_allclose(float(r["D"]), d, rtol=0.0, atol=1e-13)
    out = []
    for n in COUNTS:
        nseed = COUNTS[n] if count is None else count
        if nseed < 2:
            raise ValueError("bootstrap needs multiple seeds")
        rng = np.random.default_rng(841104 + n)
        # Each resample includes both copies and all step sizes for that draw.
        resamples = [rng.integers(nseed, size=(8192, nseed)) for _ in WIDTHS]
        if legacy:
            resamples = [resamples[0]] * len(WIDTHS)
        estimates = {}
        for denom in (4,) if legacy else DENOMINATORS:
            shortfalls = []
            for m, indices in zip(WIDTHS, resamples):
                series = [rows[n, m, seed, denom] for seed in range(nseed)]
                x, d, coeff = np.asarray([[float(r[k]) for r in series] for k in ("X", "D", "c")])
                if np.ptp(coeff) > 1e-13:
                    raise ValueError("inconsistent kernel slope")
                xx, xd = x**2, x * (coeff * x - d)
                if static_records is None:
                    s = np.r_[xd.sum() / xx.sum(), xd[indices].sum(axis=1) / xx[indices].sum(axis=1)]
                else:
                    ref = [static[n, m, i] for i in range(nseed)]
                    expected_x2 = float(ref[0]["EX2"])
                    other_x, static_d, controlled = np.asarray(
                        [[float(r[k]) for r in ref] for k in ("X", "D", "controlled_score")]
                    )
                    np.testing.assert_allclose(other_x, x, rtol=0, atol=3e-12)
                    # Decompose the true score into motion plus static disorder.
                    # The conditional static residual has the same expectation
                    # as X(cX-D_static). E[X²] is known analytically.
                    motion = x * (static_d - d)
                    static_score = controlled / expected_x2
                    s = np.r_[
                        motion.sum() / xx.sum() + static_score.mean(),
                        motion[indices].sum(axis=1) / xx[indices].sum(axis=1)
                        + static_score[indices].mean(axis=1),
                    ]
                if np.min(s) <= 0:
                    raise ValueError("nonpositive bootstrap shortfall, cannot take logs")
                shortfalls.append(s)
            quantities = estimate(np.asarray(shortfalls))
            estimates[denom] = quantities
            for name, vals in quantities.items():
                out.append(dict(n=n, count=nseed, step=1 / denom, metric=name, **interval(vals)))
        if not legacy:
            for name in estimates[4]:
                diff = estimates[32][name] - estimates[4][name]
                out.append(dict(n=n, count=nseed, step="1/32 minus 1/4", metric=name, **interval(diff)))
            for m in WIDTHS:
                full = [rows[n, m, i, d] for i in range(nseed) for d in DENOMINATORS]
                tail = max(n**2 * (float(r["tail_slow"]) + float(r["tail_fast"])) for r in full)
                out.append(
                    dict(
                        n=n,
                        count=nseed,
                        step="all main",
                        metric=f"max_scaled_continuation_m{m}",
                        estimate=tail,
                        low95="",
                        high95="",
                    )
                )
                seeds = range(min(nseed, SUBSET))
                worst = max(
                    abs(float(rows[n, m, s, 128]["D"]) - float(rows[n, m, s, 32]["D"])) for s in seeds
                )
                out.append(
                    dict(
                        n=n,
                        count=len(seeds),
                        step="1/128 minus 1/32",
                        metric=f"max_abs_D_change_m{m}",
                        estimate=worst,
                        low95="",
                        high95="",
                    )
                )
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--legacy", action="store_true", help="nested-width release data, step 1/4 only")
    p.add_argument(
        "--count", type=int, help="analyze first K independent seeds instead of full release counts"
    )
    p.add_argument(
        "--static", type=Path, help="use 1C controlled static score on the same seeds as input"
    )
    args = p.parse_args()
    rows = summarize(
        read(args.input), args.legacy, args.count, read(args.static) if args.static else None
    )
    with args.output.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
