"""Pair the conditional boundary prediction with each trained network and its own empirical interpolant."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import csv
from pathlib import Path

from predecessor_path import predecessor_checkout

import numpy as np

from gaussian_kink import evaluate, library
from static_ntk import WIDTHS, estimate, geometry, statistics

COUNTS = {3: 200, 5: 128, 7: 96, 9: 64, 11: 48}


def seed_endpoints(task):
    seed, lib, cohort = task
    solver = library(lib)
    ns = [n for n, count in COUNTS.items() if seed < count and (cohort == "original" or n <= 5)]
    rng = np.random.default_rng(np.random.SeedSequence([229731, seed, 0]))
    aggregates = {}
    previous = 0
    rows = []
    for m in WIDTHS if cohort == "original" else WIDTHS[-3:]:
        if cohort == "independent":
            rng = np.random.default_rng(np.random.SeedSequence([229731, seed, 1, m, 5]))
            previous = 0
            aggregates.clear()
        for start in range(previous, m, 32768):
            params = rng.standard_normal((min(32768, m - start), 3))
            for n in ns:
                block = statistics(params, geometry(n)[0])
                if n in aggregates:
                    aggregates[n] = [a + b for a, b in zip(aggregates[n], block)]
                else:
                    aggregates[n] = block
        previous = m
        for n in ns:
            acc = aggregates[n]
            stat = estimate(n, m, seed, acc)
            r = 1 + geometry(n)[0][:, 0] - acc[5] / np.sqrt(m)
            np.testing.assert_allclose(r.mean(), stat["X"], atol=1e-13)
            row = dict(
                n=n,
                m=m,
                seed=seed,
                cohort=cohort,
                X=stat["X"],
                q0=stat["q0"],
                EX2=stat["EX2"],
                Z_slow=stat["Z_slow"],
                Z_fast=stat["Z_fast"],
            )
            for label, tau in (("slow", 0.5), ("fast", 2.0)):
                prediction, ambiguous = evaluate(solver, r[None, :], tau, 0.0175, 32)
                if ambiguous.item():
                    raise ValueError(f"Repelling-mass ambiguity at {n,m,seed,cohort,tau}")
                row[f"F_{label}"] = prediction.item()
            rows.append(row)
    return rows


def load(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def write(path, rows):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def summaries(root, release, data):
    indexed = {(r["n"], r["m"], r["seed"], r["cohort"]): r for r in data}
    grouped = defaultdict(list)
    for cohort, file in (
        ("original", release / "layer-rates/width-runs.csv"),
        ("independent", root / "refinement-runs.csv"),
    ):
        for endpoint in load(file):
            n, m, s = (int(endpoint[k]) for k in ("n", "m", "seed"))
            z = indexed[n, m, s, cohort]
            for field in ("X", "q0"):
                np.testing.assert_allclose(z[field], float(endpoint[field]), rtol=0, atol=2e-11)
            sign_weight = z["X"] / z["EX2"]
            f = sign_weight * np.array([z["F_slow"], z["F_fast"]])
            observed = (
                sign_weight
                * np.sqrt(m)
                * n
                * n
                * np.array(
                    [float(endpoint["mean_" + label]) - z["Z_" + label] for label in ("slow", "fast")]
                )
            )
            grouped[cohort, n, m, float(endpoint["step"])].append(
                (s, np.r_[f, f[1] - f[0]], np.r_[observed, observed[1] - observed[0]])
            )
    result = []
    for (cohort, n, m, h), rows in sorted(grouped.items()):
        rows.sort(key=lambda r: r[0])
        ids, model, actual = zip(*rows)
        count = len(ids)
        assert list(ids) == list(range(count))
        model, actual = np.array(model), np.array(actual)
        delta = actual - model
        boot = np.random.default_rng(935052).integers(count, size=(4096, count))
        low, high = np.quantile(delta[boot].mean(axis=1), (0.025, 0.975), axis=0)
        for k, label in enumerate(("slow", "fast", "paired")):
            result.append(
                dict(
                    cohort=cohort,
                    n=n,
                    m=m,
                    step=h,
                    component=label,
                    samples=count,
                    observed=actual[:, k].mean(),
                    prediction=model[:, k].mean(),
                    difference=delta[:, k].mean(),
                    low95=low[k],
                    high95=high[k],
                    correlation=np.corrcoef(actual[:, k], model[:, k])[0, 1],
                    variance_ratio=actual[:, k].var() / delta[:, k].var(),
                )
            )
    write(root / "gaussian-kink-matched-summary.csv", result)
    fits = []
    for n in COUNTS:
        for k in (3, 4):
            widths = np.array(WIDTHS[-k:], dtype=float)
            # Rows retain each nested seed across widths.
            differences = np.array(
                [
                    [
                        actual[2] - model[2]
                        for _, model, actual in sorted(
                            grouped["original", n, m, 0.25], key=lambda r: r[0]
                        )
                    ]
                    for m in widths
                ]
            ).T
            covariance = np.cov(differences.T)
            count = len(differences)
            indices = np.random.default_rng(93507).integers(count, size=(4096, count))
            for gamma in (0.25, 0.5):
                X = np.column_stack((np.ones(k), (widths / widths[0]) ** (-gamma)))
                weighted = np.linalg.solve(covariance, X)
                regression = np.linalg.solve(X.T @ weighted, weighted.T)
                intercept = differences @ regression[0]
                low, high = np.quantile(intercept[indices].mean(axis=1), (0.025, 0.975))
                fits.append(
                    dict(
                        n=n,
                        width_count=k,
                        first_width=int(widths[0]),
                        gamma=gamma,
                        samples=count,
                        intercept=intercept.mean(),
                        low95=low,
                        high95=high,
                    )
                )
    write(root / "gaussian-kink-matched-fits.csv", fits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--release", type=Path)
    parser.add_argument("--results", type=Path, default=Path("results"))
    parser.add_argument("--workers", type=int, default=6)
    p = parser.parse_args()
    p.release = predecessor_checkout(p.release)
    tasks = (
        (s, p.library, c) for c in ("original", "independent") for s in range(max(COUNTS.values()))
    )
    with ProcessPoolExecutor(p.workers) as pool:
        data = [r for block in pool.map(seed_endpoints, tasks) for r in block]
    write(p.results / "gaussian-kink-matched.csv", data)
    summaries(p.results, p.release, data)


if __name__ == "__main__":
    main()
