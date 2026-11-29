"""Audit the fixed experimental design, measurements and identities without rerunning the sweep."""

import argparse
import csv
import hashlib
import math
import os
from itertools import product
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
R = ROOT / "results"
CHECKED_FILES = set()
WIDTHS = tuple(512 * 4**j for j in range(6))
WIDE = WIDTHS[-3:]
COUNTS = {3: 200, 5: 128, 7: 96}
GRIDS = tuple(COUNTS)
SMOOTH = [("softplus", 2), ("softplus", 5), ("softplus", 20), ("gelu", 0), ("relu2", 0)]
LEAK = [("leakyrelu", g) for g in (0.1, 0.25, 0.5)]
ACT = SMOOTH + LEAK
RATES = (0.25, 0.5, 1, 2, 4)
TARGETS = ("constant", "1+cos")
ANTIGRIDS = (3, 5, 7, 9, 11, 15)
AUX = (64, 128, 256, 384)
TEXT = {
    "activation",
    "method",
    "model",
    "readout",
    "target",
    "metric",
    "widths",
    "component",
    "observable",
    "initialization",
    "flow",
    "status",
    "channel",
    "rule",
    "law",
    "mode",
    "cohort",
    "statistic",
    "covers",
    "covered",
    "estimator",
    "test",
    "zero_in_difference",
    "rel_margin_pass",
    "model_inside",
    "rounds_to_model_3sf",
}
RAWKEY = ("n", "m", "seed")
ACTKEY = ("n", "m", "seed", "activation", "param")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def near(a, b, context, tol=4e-11):
    require(math.isclose(a, b, rel_tol=2e-10, abs_tol=tol), f"{context}: {a} vs {b}")


def records(name, *, summary=False, labels=()):
    path = ROOT / name
    CHECKED_FILES.add(path.resolve())
    with path.open(newline="") as stream:
        reader = csv.DictReader(stream)
        require(
            len(reader.fieldnames or []) == len(set(reader.fieldnames or [])),
            f"{name}: duplicate column",
        )
        rows = []
        for line, raw in enumerate(reader, 2):
            row = {}
            for k, v in raw.items():
                require(k is not None and v is not None, f"{name}:{line}: ragged row")
                categorical = k in TEXT and not (
                    k == "model" and name.endswith("gaussian-kink-comparison.csv")
                )
                if (
                    categorical
                    or k in labels
                    or (k in ("step", "tau") and summary)
                    or (summary and v == "")
                ):
                    row[k] = v
                else:
                    val = float(v)
                    open_shell = k == "upper" and "frozen-radial-" in name and val == math.inf
                    require(math.isfinite(val) or open_shell, f"{name}:{line} {k}={v}")
                    row[k] = val
            rows.append(row)
    require(rows, f"{name}: empty CSV")
    return rows


def design(name, columns, expected, *, summary=False, labels=()):
    exp = set(expected)
    indexed = {}
    for row in records(name, summary=summary, labels=labels):
        k = tuple(row[f] for f in columns)
        require(k not in indexed, f"{name}: duplicate {k}")
        indexed[k] = row
    missing, extra = exp - indexed.keys(), indexed.keys() - exp
    require(
        not missing and not extra,
        f"{name}: expected {len(exp)}, found {len(indexed)}. "
        f"Missing {len(missing)} {list(missing)[:2]}, extra {len(extra)} {list(extra)[:2]}",
    )
    return indexed


def cohorts(widths=WIDTHS, counts=COUNTS, start=0):
    return [(n, m, s) for n, c in counts.items() for m in widths for s in range(start, start + c)]


def activation_grid(acts, widths, ids):
    return [(n, m, s, a, p) for n, m, s in product(GRIDS, widths, ids) for a, p in acts]


def contrast(row, slow, fast, d):
    near(row[d], row["n"] ** 2 * (row[slow] - row[fast]), (row["n"], row["m"], row["seed"], d))


def check_frozen():
    primary = design("results/frozen.csv", RAWKEY, cohorts())
    repeats = design("results/frozen-refinement.csv", RAWKEY, product(GRIDS, WIDTHS, range(8)))
    for group, h in ((primary, 0.25), (repeats, 0.125)):
        for k, r in group.items():
            contrast(r, "mean_slow", "mean_fast", "D")
            contrast(r, "mean_live_slow", "mean_live_fast", "D_live")
            near(r["X"], primary[k]["X"], k)
            require(r["h"] == h, f"{k}: incorrect frozen step")
    extra = design(
        "results/frozen-extra.csv", RAWKEY, cohorts(counts={3: 1024, 5: 256, 7: 256}, start=1024)
    )
    for k, r in extra.items():
        contrast(r, "Z_slow", "Z_fast", "D")
        n = k[0]
        delta = n * n * (r["live_slow"] - r["frozen_slow"] - r["live_fast"] + r["frozen_fast"])
        near(sum(r[f"shell_{i}"] for i in range(10)), delta, k, tol=3e-10)
    mirrord = design(
        "results/frozen-mirrored.csv", (*RAWKEY, "tau"), product(GRIDS, WIDTHS, range(256), (0.5, 2))
    )
    refinement = design(
        "results/frozen-mirrored-refinement.csv",
        (*RAWKEY, "tau"),
        product(GRIDS, WIDTHS, range(8), (0.5, 2)),
    )
    control = design("results/frozen-mirrored-control.csv", (*RAWKEY, "tau"), mirrord)
    for k, r in mirrord.items():
        near(r["X"], 1, k)
        near(r["n"] ** 2 * (r["Z_static"] - r["Z_infinite"]), control[k]["scaled_raw"], k)
        if k in refinement:
            near(r["Z_static"], refinement[k]["Z_static"], k)
    stats = design(
        "results/frozen-summary.csv",
        ("n", "m", "observable"),
        product(GRIDS, WIDTHS, ("D", "D_live")),
        summary=True,
    )
    for (n, m, d), r in stats.items():
        group = [primary[n, m, s] for s in range(COUNTS[n])]
        slope = sum(t["X"] * t[d] for t in group) / sum(t["X"] ** 2 for t in group)
        near(r["raw_shortfall"], group[0]["c"] - slope, (n, m, d))
    for name, count in [
        ("frozen-trends", 18),
        ("frozen-models", 24),
        ("frozen-quadratic", 36),
        ("frozen-extra-models", 36),
        ("frozen-extra-summary", 54),
        ("frozen-mirrored-summary", 846),
        ("frozen-mirrored-trends", 282),
        ("frozen-radial-cumulative", 27),
        ("frozen-radial-slopes", 30),
        ("frozen-radial-means", 180),
    ]:
        require(len(records(f"results/{name}.csv", summary=True)) == count, name)


def check_static():
    raw = design("results/1c/static.csv", RAWKEY, cohorts())
    quad = design("results/1c/quadratic.csv", RAWKEY, cohorts())
    fixed = design("results/frozen.csv", RAWKEY, cohorts())
    for k, r in raw.items():
        contrast(r, "Z_slow", "Z_fast", "D")
        near(r["X"], fixed[k]["X"], k)
        near(r["raw_score"], r["X"] * (r["c"] * r["X"] - r["D"]), k)
        near(r["conditional_score"] - r["linear_score"], r["controlled_score"], k)
    stats = design("results/1c/summary.csv", ("n", "m"), product(GRIDS, WIDTHS))
    for (n, m), r in stats.items():
        g = [raw[n, m, s] for s in range(COUNTS[n])]
        near(r["raw_shortfall"], sum(z["raw_score"] for z in g) / sum(z["X"] ** 2 for z in g), (n, m))
        near(
            r["controlled_shortfall"], sum(z["controlled_score"] / z["EX2"] for z in g) / len(g), (n, m)
        )
        for s, z in enumerate(g):
            key = n, m, s
            near(
                quad[key]["quadratic_adjusted"],
                z["controlled_score"]
                - quad[key]["quadratic_score"]
                + r["delta_prefactor"] * z["EX2"] / m,
                key,
            )


def check_smooth_quadrature():
    all_acts = [("softplus", 2), ("softplus", 5), ("gelu", 0)]
    for suffix, rules, widths, acts, h in [
        ("coarse", ("coarse",), WIDTHS[2:5], all_acts, 0.25),
        ("medium", ("medium",), WIDTHS[2:5], all_acts, 0.25),
        ("fine", ("fine",), (131072,), all_acts, 0.25),
        ("refined", ("fine",), (131072,), all_acts, 0.125),
        ("sharper", ("higher", "highest"), (131072,), [("softplus", 5)], 0.125),
        ("largest", ("fine",), (524288,), [("softplus", 2), ("gelu", 0)], 0.125),
        ("largest5", ("higher",), (524288,), [("softplus", 5)], 0.125),
    ]:
        rows = design(
            f"results/smooth-quadrature-{suffix}.csv",
            ("n", "m", "activation", "param", "tau", "rule"),
            (
                (n, m, a, p, tau, rule)
                for n, m, tau, rule in product(GRIDS, widths, (0.5, 2), rules)
                for a, p in acts
            ),
        )
        for k, r in rows.items():
            near(r["step"], h, k)
            near(
                r["scaled_motion"],
                r["m"] * r["n"] ** 2 * (r["Y"] - r["residual_projection"] - r["Z_static"]),
                k,
                tol=2e-8,
            )
    rows = design(
        "results/smooth-quadrature-summary.csv",
        ("n", "activation", "param"),
        ((n, a, p) for n in GRIDS for a, p in all_acts),
    )
    for k, r in rows.items():
        near(r["diagnostic_sum"], r["static_prefactor"] + r["dynamic_m"], k)


def check_activations():
    check_smooth_quadrature()
    kernels = design(
        "kernel-reference.csv",
        ("activation", "param", "n"),
        ((a, p, n) for a, p in [("relu", 0)] + ACT for n in GRIDS),
    )
    for (a, p, n), r in kernels.items():
        near(r["c"], n * n * (r["b_slow"] - r["b_fast"]), (a, p, n))
    design("results/endpoint-check.csv", ("activation", "param", "N"), kernels)
    main = {}
    for name, acts, widths, ids, production in [
        ("smooth-pilot", SMOOTH, WIDTHS, range(2), True),
        ("smooth", SMOOTH, WIDTHS, range(2, 32), True),
        ("step-refinement", SMOOTH, (512, 8192, 524288), [0], False),
        ("crossover", [("softplus", 20)], AUX, range(32), False),
        ("crossover-extra", [("softplus", 20)], (*AUX, 512, 2048), range(32, 256), False),
    ]:
        data = design(f"results/activation-flow-{name}.csv", ACTKEY, activation_grid(acts, widths, ids))
        for k, r in data.items():
            contrast(r, "mean_slow", "mean_fast", "D")
            contrast(r, "static_slow", "static_fast", "D_static")
            require(max(r["rms_slow"], r["rms_fast"]) <= 1.01e-10, f"{k}: stopping criterion")
        if production:
            main.update(data)
    tolerance_check = design(
        "results/activation-flow-tolerance-check.csv",
        ACTKEY,
        activation_grid([("softplus", 2), ("gelu", 0)], (524288,), range(2)),
    )
    for k, r in tolerance_check.items():
        near(r["X"], main[k]["X"], k)
        require(max(r["rms_slow"], r["rms_fast"]) <= 5.01e-13, k)
    extension = design(
        "results/activation-flow-smooth-extension.csv",
        ACTKEY,
        [(*k, a, p) for k in cohorts() if k[2] >= 32 for a, p in SMOOTH],
    )
    for k, r in extension.items():
        contrast(r, "mean_slow", "mean_fast", "D")
        contrast(r, "static_slow", "static_fast", "D_static")
        require(max(r["rms_slow"], r["rms_fast"]) <= 1.01e-10, k)
    main.update(extension)
    reversed_flow = design(
        "results/activation-flow-softplus2-readout-reversed.csv",
        ACTKEY,
        [(*k, "softplus", 2) for k in cohorts()],
    )
    for k, r in reversed_flow.items():
        near(r["X"] + main[k]["X"], 2, k)
        near(r["q0"] + main[k]["q0"], 0, k)
        contrast(r, "mean_slow", "mean_fast", "D")
        contrast(r, "static_slow", "static_fast", "D_static")
        require(r["initialization"] == "iid_readout_reversed", k)
        require(max(r["rms_slow"], r["rms_fast"]) <= 1.01e-10, k)
    mirrored = design(
        "results/activation-flow-mirrored.csv", ACTKEY, activation_grid(SMOOTH, WIDTHS, range(8))
    )
    for k, r in mirrored.items():
        near(r["X"], 1, k)
        contrast(r, "mean_slow", "mean_fast", "D")
        near(r["motion"], r["D"] - r["D_static"], k)
        near(r["abs_motion"], abs(r["motion"]), k)
    difficult = (("softplus", 2, 5), ("softplus", 5, 5), ("gelu", 0, 5), ("gelu", 0, 7))
    extra_mirror = design(
        "results/activation-flow-mirrored-holdout.csv",
        ACTKEY,
        ((n, m, s, a, p) for a, p, n in difficult for m in WIDTHS for s in range(8, 96)),
    )
    holdout_refine = design(
        "results/activation-flow-mirrored-refinement.csv",
        ACTKEY,
        [(n, 524288, 8, a, p) for a, p, n in difficult],
    )
    for k, r in holdout_refine.items():
        near(r["D_static"], extra_mirror[k]["D_static"], k)
        near(r["step"], 0.0625, k)
    for k, r in extra_mirror.items():
        near(r["X"], 1, k)
        contrast(r, "mean_slow", "mean_fast", "D")
        near(r["motion"], r["D"] - r["D_static"], k)
    mirror_static = design(
        "results/1c/static_mirror_smooth.csv", ACTKEY, activation_grid(SMOOTH, WIDTHS, range(96))
    )
    for k, r in mirror_static.items():
        near(r["X"], 1, k)
        contrast(r, "Z_slow", "Z_fast", "D_static")
        if k in mirrored:
            near(r["D_static"], mirrored[k]["D_static"], k, tol=2e-9)
    leaky = design("results/leaky.csv", ACTKEY, [(*k, a, p) for k in cohorts() for a, p in LEAK])
    for k, r in leaky.items():
        contrast(r, "mean_slow", "mean_fast", "D")
        contrast(r, "static_slow", "static_fast", "D_static")
        require(max(r["rms_slow"], r["rms_fast"]) <= 1.01e-10, f"{k}: stopping criterion")
    repeat = design("results/leaky-refinement.csv", ACTKEY, activation_grid(LEAK, WIDTHS, range(3)))
    for k, r in repeat.items():
        near(r["X"], leaky[k]["X"], k)
        near(r["step"], 0.125, k)
        contrast(r, "mean_slow", "mean_fast", "D")
    batch_check = design(
        "results/activation-flow-batch-check.csv",
        ACTKEY,
        [(7, 524288, s, a, p) for s in range(2) for a, p in (("softplus", 2), ("gelu", 0))],
    )
    batch_cpu = design(
        "results/activation-flow-batch-cpu-check.csv",
        ACTKEY,
        activation_grid([("softplus", 2), ("gelu", 0), ("relu2", 0)], (512, 8192), range(2)),
    )
    for k, r in (batch_check | batch_cpu).items():
        for field in ("D", "D_static", "X"):
            near(r[field], main[k][field], k, tol=5e-9)
    direct = design(
        "results/activation-flow-dop853.csv",
        (*ACTKEY, "tau"),
        [(3, 512, 0, a, p, tau) for a, p in SMOOTH for tau in (0.5, 2)],
    )
    for (*cell, tau), r in direct.items():
        k = tuple(cell)
        label = "slow" if tau == 0.5 else "fast"
        near(r["population_etd4"], main[k][f"mean_{label}"], k)
        near(r["scaled_error"], r["n"] ** 2 * (r["population_etd4"] - r["population_dop853"]), k)
    main.update(leaky)
    anchors = design(
        "results/activation-static-control.csv", ACTKEY, activation_grid(ACT, WIDTHS, range(64))
    )
    second = design("results/1c/static_activation.csv", ACTKEY, activation_grid(ACT, WIDTHS, range(32)))
    for k, r in anchors.items():
        near(r["static_score"], (r["X"] * (r["c"] * r["X"] - r["D_static"]) + r["C"]) / r["EX2"], k)
        for other in (main, second):
            if k in other:
                near(r["X"], other[k]["X"], k, tol=2e-9)
                near(r["D_static"], other[k]["D_static"], k, tol=2e-9)
    for prefix in ("activation", "activation-H"):
        design(
            f"results/{prefix}-fits.csv",
            ("activation", "param", "n", "min_width", "metric"),
            (
                (a, p, n, m, metric)
                for a, p in ACT
                for n, m, metric in product(GRIDS, (512, 8192), ("shortfall", "absolute_dynamic"))
            ),
            summary=True,
        )
        cells = design(
            f"results/{prefix}-summary.csv",
            ("n", "m", "activation", "param"),
            ((n, m, a, p) for n, m in product(GRIDS, WIDTHS) for a, p in ACT),
        )
        for (n, m, a, p), r in cells.items():
            count = COUNTS[n]
            flow = [main[n, m, s, a, p] for s in range(count)]
            observed = [
                z["D"] if prefix == "activation" else n * n * (z["mean_H_slow"] - z["mean_H_fast"])
                for z in flow
            ]
            denom = anchors[n, m, 0, a, p]["EX2"]
            near(
                r["raw"],
                kernels[a, p, n]["c"]
                - sum(z["X"] * d for z, d in zip(flow, observed)) / sum(z["X"] ** 2 for z in flow),
                (n, m),
            )
            near(
                r["dynamic"],
                sum(z["X"] * (z["D_static"] - d) for z, d in zip(flow, observed)) / count / denom,
                (n, m),
            )
            near(
                r["static"],
                sum(second[n, m, s, a, p]["controlled_shortfall"] for s in range(32)) / 32,
                (n, m),
            )
            near(r["shortfall"], r["static"] + r["dynamic"], (n, m))
            near(
                r["abs_dynamic"],
                sum(abs(z["X"] * (z["D_static"] - d)) for z, d in zip(flow, observed)) / count / denom,
                (n, m),
            )
    design(
        "results/activation-flow-crossover-anchors.csv",
        ACTKEY,
        activation_grid([("softplus", 20)], (*AUX, 512, 2048), range(256)),
    )
    for name, c in [
        ("activation-family", 48),
        ("activation-family-mirrored", 30),
        ("activation-family-mirrored-initial", 30),
        ("static-mirror-smooth-prefactors", 15),
        ("static-mirror-smooth-exact-cells", 90),
        ("static-mirror-smooth-exact-fits", 180),
        ("static-mirror-smooth-holdout-cells", 24),
        ("static-mirror-smooth-holdout-fits", 48),
        ("static-mirror-smooth-pooled-cells", 24),
        ("static-mirror-smooth-pooled-fits", 48),
        ("activation-flow-horizon-slopes", 90),
        ("leaky-cells", 54),
        ("leaky-trends", 9),
        ("leaky-amplitude", 9),
        ("leaky-step-check", 54),
        ("static-mirror-smooth-cells", 90),
        ("static-mirror-smooth-fits", 180),
        ("activation-flow-mirrored-summary", 90),
        ("activation-flow-mirrored-fits", 15),
        ("activation-flow-crossover-summary-comparison", 3),
        ("activation-flow-crossover-summary", 18),
        ("activation-flow-refinement-summary", 45),
        ("activation-flow-horizon-summary", 15),
    ]:
        require(len(records(f"results/{name}.csv", summary=True)) == c, name)


def check_supplementary_flows():
    sliding = design(
        "results/1d/antisymmetric_sliding.csv",
        (*RAWKEY, "target", "step"),
        product((3, 5), (512, 2048), range(8), TARGETS, ("0.25", "0.0625", "0.015625")),
        summary=True,
    )
    successful = 0
    for k, r in sliding.items():
        if r["status"] == "ok":
            successful += 1
            near(r["scaled_difference"], r["n"] ** 2 * (r["clamped_Y"] - r["heun_Y"]), k)
            near(
                r["occupied_face_time_fraction"],
                r["contact_time"] / (r["n"] * r["m"] * r["horizon"]),
                k,
            )
        else:
            require(r["status"].startswith("competing events") and r["clamped_Y"] == "", k)
    print(f"Event solver reported an endpoint for {successful} of {len(sliding)} attempted runs")
    require(successful > 0, "no event trajectories returned an endpoint")
    names = ("readout", "hidden", "hidden_frozen_gates", "hidden_gate_change")
    for stem, widths in (("kernel_drift", WIDTHS), ("kernel_drift_refined", (512, 524288))):
        data = design(
            f"results/{stem}.csv",
            ("n", "m", "tau", "time", "channel"),
            product((3, 5), widths, ("0.5", "2.0"), (0, 1, 4, 16, 64), names),
            summary=True,
        )
        for n, m, tau, time in product((3, 5), widths, ("0.5", "2.0"), (0, 1, 4, 16, 64)):
            k = n, m, tau, time
            for field in ("n2_rate", "n2_rate_kernel", "alias_energy"):
                near(
                    data[(*k, "hidden")][field],
                    data[(*k, "hidden_frozen_gates")][field] + data[(*k, "hidden_gate_change")][field],
                    k,
                )
        with zipfile.ZipFile(R / f"{stem}.npz") as archive:
            expected = {f"{key}.npy" for key in ("m", "n", "seed", "tau", "time", "h", "channel")}
            expected.update(f"{key}_{n}.npy" for key in ("A", "q", "energy", "f", "Y") for n in (3, 5))
            require(set(archive.namelist()) == expected and archive.testzip() is None, stem)
    design("results/initialization-comparison.csv", ("n", "m"), product((3, 5, 7, 9, 11), WIDTHS))


def check_mirrors():
    check_supplementary_flows()
    fields = (*RAWKEY, "target", "tau", "step")
    main = design(
        "results/1d/antisymmetric_runs.csv",
        fields,
        product(ANTIGRIDS, WIDTHS, range(24), TARGETS, RATES, (0.25,)),
    )
    repeats = design(
        "results/1d/antisymmetric_contacts.csv",
        fields,
        product((3, 7, 15), (8192,), range(8), TARGETS, (2,), (0.25, 0.0625, 0.015625)),
    )
    for k, r in [*main.items(), *repeats.items()]:
        n, m, *_ = k
        for z, field in [("Z_infinite", "scaled_shift"), ("Z_static", "scaled_motion")]:
            near(r[field], n * n * (r["Y"] - r[z]), k)
        require(
            r["total_faces"] == n * m
            and 0
            <= max(r["inward_contact_faces"], r["final_flipped_faces"])
            <= r["ever_flipped_faces"]
            <= n * m
            and min(r["inward_contact_faces"], r["final_flipped_faces"]) >= 0,
            k,
        )
        if k in repeats and k in main:
            near(repeats[k]["Y"], main[k]["Y"], k)
    controls = design(
        "results/1d/antisymmetric_control.csv",
        (*RAWKEY, "target", "tau"),
        product(ANTIGRIDS, WIDTHS, range(24), TARGETS, RATES),
    )
    rows = records("results/1d/antisymmetric_cells.csv", summary=True)
    require(len(rows) == len(ANTIGRIDS) * len(WIDTHS) * (5 * 2 * 7 + 2 * 6 + 1), "antisymmetric cells")
    for r in rows:
        n, m, t = r["n"], r["m"], r["target"]
        if r["metric"] == "controlled_shift":
            tau = float(r["tau"])
            value = (
                sum(
                    main[n, m, s, t, tau, 0.25]["scaled_shift"]
                    - controls[n, m, s, t, tau]["scaled_control"]
                    for s in range(24)
                )
                / 24
            )
            near(value, r["mean"], (n, m, t, tau))
        if r["metric"] == "shortfall":
            expected = (
                sum(
                    main[n, m, s, t, 2, 0.25]["scaled_shift"]
                    - main[n, m, s, t, 0.5, 0.25]["scaled_shift"]
                    for s in range(24)
                )
                / 24
            )
            near(expected, r["mean"], (n, m, t))
    require(
        len(records("results/1d/antisymmetric_grid_scaling.csv", summary=True)) == 48,
        "antisymmetric grid scaling",
    )
    require(
        len(records("results/1d/antisymmetric_exponents.csv", summary=True)) == 408,
        "antisymmetric exponents",
    )


def check_refinement():
    counts = {n: COUNTS[n] for n in (3, 5)}
    base = cohorts(WIDE, counts)
    raw = design(
        "results/refinement-runs.csv",
        (*RAWKEY, "step"),
        (
            (*k, h)
            for k in base
            for h in (0.25, 0.125, 0.0625, 0.03125, 0.0078125)
            if h != 0.0078125 or k[2] < 3
        ),
    )
    stat = design("results/refinement-static.csv", RAWKEY, base)
    for (*k, h), r in raw.items():
        contrast(r, "mean_slow", "mean_fast", "D")
        near(r["X"], stat[tuple(k)]["X"], k)
    for controlled in (False, True):
        name = "controlled" if controlled else "summary"
        rows = records(f"results/refinement-{name}.csv", summary=True)
        require(len(rows) == 72, f"refinement {name}")
        for r in rows:
            if not (r["metric"].startswith("shortfall_m") and r["step"].startswith("0.")):
                continue
            n, m, h = r["n"], int(r["metric"][11:]), float(r["step"])
            data = [raw[n, m, s, h] for s in range(counts[n])]
            den = sum(v["X"] ** 2 for v in data)
            if controlled:
                ref = [stat[n, m, s] for s in range(counts[n])]
                value = sum(v["X"] * (z["D"] - v["D"]) for z, v in zip(ref, data)) / den
                value += sum(z["controlled_score"] / z["EX2"] for z in ref) / counts[n]
            else:
                value = sum(v["X"] * (v["c"] * v["X"] - v["D"]) for v in data) / den
            near(r["estimate"], value, (n, m, h))


def check_iid_transport():
    grids = (3, 5, 7, 9, 11)
    files = (
        ("iid", 16, (8,), 0.035, 32),
        ("iid-refined", 16, (8, 10, 12), 0.0175, 32),
        ("time-check", 4, (8,), 0.00875, 32),
        ("tail-check", 4, (8,), 0.00875, 48),
    )
    estimates = {}
    for name, repeats, levels, step, tail in files:
        rows = design(
            f"results/gaussian-kink-{name}.csv",
            ("n", "scramble", "log_size"),
            product(grids, range(repeats), levels),
        )
        for (n, scramble, level), r in rows.items():
            require(r["law"] == "iid" and r["target"] == "cosine", name)
            require((r["samples"], r["h"], r["tail"]) == (2 ** (level + 1), step, tail), name)
            require(r["choice"] == 0 and r["conflict_steps"] == 0, name)
            near(r["kappa"], r["fast"] - r["slow"], (n, scramble, level))
            near(r["predicted_shortfall"], r["kappa"] / math.sqrt(WIDTHS[-1]), name)
        estimates[name] = rows
    computed = estimates["iid-refined"]
    summary = design("results/gaussian-kink-summary.csv", ("n",), ((n,) for n in grids))
    for (n,), r in summary.items():
        for field in ("slow", "unit", "fast", "kappa"):
            values = [computed[n, s, 12][field] for s in range(16)]
            mean = sum(values) / 16
            near(r[field], mean, (n, field))
            se = math.sqrt(sum((value - mean) ** 2 for value in values) / (15 * 16))
            near(r[f"{field}_rqmc_half95"], 2.131449545559323 * se, (n, field))
        near(r["kappa_per_n"], r["kappa"] / n, n)
    compared = design(
        "results/gaussian-kink-comparison.csv",
        ("n", "m", "component"),
        product(grids, WIDTHS, ("slow", "fast", "kappa")),
    )
    for (n, m, k), r in compared.items():
        near(r["model"], summary[n,][k] / math.sqrt(m), (n, m, k))
        near(r["model_minus_empirical"], r["model"] - r["empirical"], (n, m, k))
        require(r["within"] == int(r["low95"] <= r["model"] <= r["high95"]), (n, m, k))
    faces = design(
        "results/gaussian-kink-faces.csv",
        ("n", "tau", "orientation"),
        product(grids, (0.5, 1, 2), (0, 1)),
    )
    for k, r in faces.items():
        require(abs(r["finer"] - r["exact"]) < 1e-5, k)


def check_matched_transport():
    counts = {**COUNTS, 9: 64, 11: 48}
    cells = [(*k, "original") for k in cohorts(counts=counts)]
    independent = cohorts(widths=WIDE, counts={n: counts[n] for n in (3, 5)})
    cells.extend((*k, "independent") for k in independent)
    rows = design("results/gaussian-kink-matched.csv", (*RAWKEY, "cohort"), cells)
    for cohort, name in (("original", "1c/static"), ("independent", "refinement-static")):
        for r in records(f"results/{name}.csv"):
            k = (r["n"], r["m"], r["seed"], cohort)
            for field in ("X", "q0", "EX2", "Z_slow", "Z_fast"):
                near(rows[k][field], r[field], k)
    obs = [
        (n, m, 0.25, "original", k) for n, m, k in product(counts, WIDTHS, ("slow", "fast", "paired"))
    ]
    obs.extend(
        (n, m, h, "independent", k)
        for n, m, h, k in product(
            (3, 5), WIDE, (0.25, 0.125, 0.0625, 0.03125, 0.0078125), ("slow", "fast", "paired")
        )
    )
    summary = design(
        "results/gaussian-kink-matched-summary.csv", ("n", "m", "step", "cohort", "component"), obs
    )
    for (n, m, h, cohort, k), r in summary.items():
        near(r["difference"], r["observed"] - r["prediction"], (n, m, h, cohort, k))
        require(-1 <= r["correlation"] <= 1 and r["variance_ratio"] >= 0, (n, m, h, cohort, k))
        count = 3 if h == 0.0078125 else counts[n]
        require(r["samples"] == count, (n, m, h, cohort, k))
        raw = [rows[n, m, s, cohort] for s in range(count)]

        def predicted(z):
            f = z["F_fast"] - z["F_slow"] if k == "paired" else z[f"F_{k}"]
            return z["X"] * f / z["EX2"]

        near(r["prediction"], sum(map(predicted, raw)) / count, (n, m, h, cohort, k))

    design(
        "results/gaussian-kink-matched-fits.csv",
        ("n", "width_count", "gamma"),
        product(counts, (3, 4), (0.25, 0.5)),
    )


def check_gaussian_smooth():
    pref = design("results/gaussian-static-prefactors.csv", ("n",), ((n,) for n in GRIDS))
    static = design("results/gaussian-static.csv", RAWKEY, product(GRIDS, WIDTHS, range(1024)))
    for (n, m, s), r in static.items():
        require((r["activation"], r["param"]) == ("softplus", 2), (n, m, s))
        contrast(r, "Z_slow", "Z_fast", "D_static")
        near(
            r["exact_controlled"],
            r["controlled_shortfall"]
            - r["diagonal_score"] / r["EX2"]
            + pref[n,]["static_prefactor"] / m,
            (n, m, s),
        )
    for name, methods in (("gaussian", ("iid",)), ("gaussian-paired", ("iid", "antithetic"))):
        cells = design(
            f"results/{name}-cells.csv", ("n", "m", "method"), product(GRIDS, WIDTHS, methods)
        )
        for (n, m, mode), r in cells.items():
            require(r["flow_seeds"] == COUNTS[n] and r["static_seeds"] == 1024, (n, m, mode))
            near(r["dynamic"], r["weighted_target"] + r["initial_output_coupling"], (n, m, mode))
            near(r["S"], r["dynamic"] + r["static"], (n, m, mode))
            near(r["root_S"], r["S"] * math.sqrt(m), (n, m, mode))
            near(r["m_S"], r["S"] * m, (n, m, mode))
            near(
                r["static"],
                sum(static[n, m, s]["exact_controlled"] for s in range(1024)) / 1024,
                (n, m, mode),
            )
        pairs = [*zip(WIDTHS[:-1], WIDTHS[1:]), (WIDTHS[0], WIDTHS[-1]), (WIDTHS[2], WIDTHS[-1])]
        design(
            f"results/{name}-contrasts.csv",
            ("n", "min_width", "max_width", "method"),
            [(n, l, h, k) for n in GRIDS for l, h in pairs for k in methods],
        )
        design(
            f"results/{name}-exponents.csv",
            ("n", "min_width", "method"),
            product(GRIDS, (512, 8192), methods),
        )
        design(
            f"results/{name}-models.csv",
            ("n", "min_width", "method", "model"),
            product(
                GRIDS,
                (512, 8192),
                methods,
                (
                    "constant",
                    "inverse",
                    "intercept_inverse",
                    "intercept_log_inverse",
                    "intercept_quarter",
                    "log_inverse",
                ),
            ),
        )
        compared = design(f"results/{name}-mirror-contrast.csv", ("n", "m"), product(GRIDS, WIDTHS))
        for (n, m), r in compared.items():
            near(r["S_difference"], r["gaussian_S"] - r["mirrored_S"], (n, m))
            near(r["root_difference"], r["S_difference"] * math.sqrt(m), (n, m))
            near(r["gaussian_S"], cells[n, m, r["mode"]]["S"], (n, m))


def check_mirror_transport():
    common = (*TARGETS, "tilted")
    coeff = design(
        "results/boundary_transport.csv",
        ("n", "tau", "target", "tolerance"),
        product(ANTIGRIDS, RATES, common, (1e-6, 1e-9)),
    )
    projected = design(
        "results/kink_projection.csv",
        ("n", "tau", "target"),
        product(ANTIGRIDS, map(str, (0.25, 0.5, 1.0, 2.0, 4.0)), TARGETS),
        summary=True,
    )
    for (n, tau, target), r in projected.items():
        ref = coeff[n, float(tau), target, 1e-9]
        near(ref["scaled_shift_coefficient"], r["single"], (n, tau, target), tol=1e-8)
        near(ref["repelling_stick_coefficient"], r["repelling_stick"], (n, tau, target), tol=1e-8)
        if target == "constant":
            near(r["single"], r["constant_formula"], (n, tau, target))
    rate_labels = ("0.25", "0.5", "1.0", "2.0", "4.0", "paired")
    calibration = design(
        "results/kink_projection_check.csv",
        ("n", "m", "tau", "target"),
        product(ANTIGRIDS, WIDTHS, rate_labels, TARGETS),
        summary=True,
    )
    for (n, m, tau, target), r in calibration.items():
        predicted = (
            projected[n, "2.0", target]["single"] - projected[n, "0.5", target]["single"]
            if tau == "paired"
            else projected[n, tau, target]["single"]
        )
        near(r["predicted"], predicted / math.sqrt(m), (n, m, tau, target))
        require((r["covers"] == "True") == (r["lo"] <= r["predicted"] <= r["hi"]), (n, m, tau, target))
    compared = design(
        "results/boundary_transport_compare.csv",
        ("n", "width", "tau", "target"),
        product(ANTIGRIDS, (*map(str, WIDTHS), "three_width_intercept"), rate_labels, TARGETS),
        summary=True,
        labels=("width",),
    )
    for k, r in compared.items():
        require((r["covered"] == "True") == (r["lo"] <= r["prediction"] <= r["hi"]), k)
        near(r["studentized"], (r["observed"] - r["prediction"]) / r["se"], k)
    multimode = design(
        "results/boundary_transport_multimode.csv",
        ("n", "tau", "tolerance"),
        product(ANTIGRIDS[1:], (0.5, 1, 2), (1e-6, 1e-9)),
    )
    require(all(r["target"] == "1+cos+.25cos2-.15sin2" for r in multimode.values()), "multimode target")
    design(
        "results/boundary_control_check.csv",
        ("n", "tau", "m"),
        product((3, 5, 9), (0.5, 2), (512, 8192)),
    )
    summaries = []
    for name, grids, widths, seeds, targets, step in (
        ("targets", (5, 7, 11), WIDE, 24, ("tilted", "second_harmonic"), 0.25),
        ("target_refinement", (5, 7), (524288,), 96, ("second_harmonic",), 0.0625),
    ):
        rows = design(
            f"results/boundary_transport_{name}.csv",
            (*RAWKEY, "target", "tau"),
            product(grids, widths, range(seeds), targets, (0.5, 2)),
        )
        for (n, m, s, target, tau), r in rows.items():
            near(
                r["scaled_coefficient"],
                math.sqrt(m) * (n * n * (r["Y"] - r["Z"]) - r["control"]),
                (n, m, s, target, tau),
            )
            require(r["step"] == step and r["rms"] < 1.01e-10, (n, m, s, target, tau))
        summaries.append((grids, widths, targets))
    for name, (grids, widths, targets) in zip(
        ("target_comparison", "target_refinement_summary"), summaries
    ):
        design(
            f"results/boundary_transport_{name}.csv",
            ("n", "m", "target", "tau"),
            product(grids, widths, targets, ("0.5", "2.0", "paired")),
            summary=True,
        )
    for name, grids, widths, seeds, step in (
        ("pilot", GRIDS, (524288, 2097152), 12, 0.0625),
        ("refined", (3,), (2097152, 8388608), 24, 0.015625),
        ("refined_small", (3,), (524288,), 24, 0.015625),
        ("8m_benchmark", (3,), (8388608,), 1, 0.03125),
        ("32m_benchmark", (3,), (33554432,), 1, 0.015625),
        ("holdout", (3,), (8388608, 33554432), 12, 0.015625),
        ("holdout_fine", (3,), (8388608,), 6, 0.00390625),
    ):
        rows = design(
            f"results/boundary_transport_precision_{name}.csv",
            (*RAWKEY, "target", "tau"),
            product(
                grids,
                widths,
                range(24, 24 + seeds) if name.startswith("holdout") else range(seeds),
                TARGETS,
                (0.5, 2),
            ),
        )
        for (n, m, s, t, tau), r in rows.items():
            k = (n, m, s, t, tau)
            near(r["adjusted"], r["scaled_static_adjusted"] - r["flux"] + r["finite_center"], k)
            near(
                r["scaled_static_adjusted"],
                math.sqrt(m)
                * (n * n * (r["Y"] - r["Z"]) - r["linear_control"] - r["quadratic_control"]),
                k,
            )
            require(r["step"] == step and r["rms"] < 1.01e-10, k)
    holdout = design(
        "results/boundary_transport_holdout_analysis.csv",
        ("target", "tau", "test"),
        product(
            TARGETS,
            ("0.5", "2.0", "paired"),
            (
                "training_forecast",
                "holdout_direct",
                "holdout_minus_forecast",
                "holdout_intercept",
                "step_change",
            ),
        ),
        summary=True,
    )
    for k, r in holdout.items():
        require(r["lo"] <= r["observed"] <= r["hi"] and r["se"] >= 0, k)
        if r["ref"] != "":
            require((r["zero_in_difference"] == "True") == (r["lo"] <= r["ref"] <= r["hi"]), k)
    precision = records("results/boundary_transport_precision_summary.csv", summary=True, labels=("m",))
    indexed = {(r["n"], r["m"], r["step"], r["target"], r["tau"], r["estimator"]): r for r in precision}
    require(len(precision) == len(indexed) == 132, "incomplete or duplicated high-width summary")
    for k, r in indexed.items():
        require(r["seeds"] == r["max_seed"] - r["min_seed"] + 1, k)
        require(r["lo"] <= r["observed"] <= r["hi"], k)
        if r["prediction"] != "":
            require((r["model_inside"] == "True") == (r["lo"] <= r["prediction"] <= r["hi"]), k)
    design(
        "results/large-n-bounds.csv",
        ("n",),
        ((n,) for n in (*ANTIGRIDS, 31, 63, 127, 255, 511, 1023, 2047)),
    )
    bounded = design("results/large-n-small-certificate.csv", ("n",), [(3,), (5,)])
    for (n,), r in bounded.items():
        value = (
            coeff[n, 2, "1+cos", 1e-9]["scaled_shift_coefficient"]
            - coeff[n, 0.5, "1+cos", 1e-9]["scaled_shift_coefficient"]
        ) / n
        require(0 < r["normalized_lower"] <= value <= r["normalized_upper"], n)


def check_boundary():
    check_iid_transport()
    check_matched_transport()
    check_mirror_transport()
    check_gaussian_smooth()
    check_continuum()
    check_critical_grid()


def check_release(release):
    path = release.resolve() / "layer-rates" / "width-runs.csv"
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    require(
        digest == "94fc8b8b38da4870f58f848d8eaa2d6a8199f45fc8bc423f635367c11a2d92e7",
        "unexpected predecessor width-run digest",
    )
    counts = {**COUNTS, 9: 64, 11: 48}
    raw = design(str(path), RAWKEY, cohorts(counts=counts))
    matched = {
        (r["n"], r["m"], r["seed"]): r
        for r in records("results/gaussian-kink-matched.csv")
        if r["cohort"] == "original"
    }
    reported = {
        (r["n"], r["m"], r["component"]): r for r in records("results/gaussian-kink-comparison.csv")
    }
    tested = {
        (r["n"], r["m"], r["component"]): r
        for r in records("results/gaussian-kink-matched-summary.csv")
        if r["cohort"] == "original"
    }
    for n, count in counts.items():
        distances = [2 * math.pi * min(i, n - i) / n for i in range(n)]
        for m in WIDTHS:
            observed = [raw[n, m, s] for s in range(count)]
            static = [matched[n, m, s] for s in range(count)]
            for s, (r, z) in enumerate(zip(observed, static)):
                for field in ("X", "q0"):
                    near(r[field], z[field], (n, m, s, field))
            xx = sum(r["X"] ** 2 for r in observed)
            motion = {}
            for k, tau in (("slow", 0.5), ("fast", 2.0)):
                lam = sum(math.sin(t) + (1 + tau) * (math.pi - t) * math.cos(t) for t in distances) / (
                    2 * math.pi * n
                )
                b = (2 + tau) / (math.pi**2 * lam)
                slope = (
                    n * n * sum(r["X"] * (r["mean_" + k] - r["q0"] - b * r["X"]) for r in observed) / xx
                )
                near(slope, reported[n, m, k]["empirical"], (n, m, k))
                motion[k] = (
                    math.sqrt(m)
                    * n
                    * n
                    * sum(
                        r["X"] * (r["mean_" + k] - z["Z_" + k]) / z["EX2"]
                        for r, z in zip(observed, static)
                    )
                    / count
                )
                near(motion[k], tested[n, m, k]["observed"], (n, m, k))
            near(motion["fast"] - motion["slow"], tested[n, m, "paired"]["observed"], (n, m))
            paired = sum(r["X"] * (r["c"] * r["X"] - r["D"]) for r in observed) / xx
            near(paired, reported[n, m, "kappa"]["empirical"], (n, m))
    print("Predecessor digest, keys, single-copy and paired comparisons passed.", flush=True)


def check_critical_grid():
    gates = design(
        "results/threshold-critical-gates.csv",
        ("n", "ratio", "tau", "time", "seed"),
        product((5, 11, 21), (2, 8, 32), (0.5, 2), (4, 16), range(32)),
    )
    summary = design(
        "results/threshold-critical-gates-summary.csv",
        ("n", "ratio", "tau", "time"),
        product((5, 11, 21), (2, 8, 32), (0.5, 2), (4, 16)),
    )
    for (n, ratio, tau, t), r in summary.items():
        members = [gates[n, ratio, tau, t, s] for s in range(32)]
        require(
            all(
                v["m"] == n * n * ratio
                and v["h"] == 0.0625
                and 0 <= v["multi_net"] <= v["any_net"] <= 1
                for v in members
            ),
            (n, ratio, tau, t),
        )
        require(r["seeds"] == len(members), (n, ratio, tau, t))
        for metric in ("multi_net", "any_net"):
            near(r[metric], sum(v[metric] for v in members) / len(members), (n, ratio, tau, t, metric))
    for tag, grids, ratios, seeds, step in (
        ("critical", (5, 7, 9, 11, 15, 19, 21), (2, 8, 32), 32, 0.25),
        ("critical-refined", (5, 15, 21), (2, 32), 4, 0.0625),
    ):
        rows = design(
            f"results/threshold-{tag}.csv", ("n", "ratio", "seed"), product(grids, ratios, range(seeds))
        )
        for (n, ratio, seed), r in rows.items():
            k = n, ratio, seed
            require(r["m"] == ratio * n * n and r["step"] == step, k)
            require(0 <= r["multi_tube"] <= 1, k)
            cv = r["linear_slow"] - r["linear_fast"]
            near(r["controlled"], r["shortfall"] + cv, k)
            near(r["static_controlled"], r["static"] + cv, k)
            near(r["dynamic"], r["shortfall"] - r["static"], k)
            near(
                r["dynamic"],
                n * n * (r["static_slow"] - r["static_fast"] - r["Y_slow"] + r["Y_fast"]),
                k,
            )
            for copy in ("slow", "fast"):
                require(0 <= r[f"multi_net_{copy}"] <= r[f"any_net_{copy}"] <= 1, k)

    layer = design(
        "results/threshold-critical-layer.csv",
        ("n", "ratio", "seed"),
        product((5, 7, 9, 11, 15, 19, 21), (2, 8, 32), range(32)),
    )
    for (n, ratio, seed), r in layer.items():
        require(r["m"] == n * n * ratio, (n, ratio, seed))
        near(
            r["centered_shortfall_control"],
            (r["flux_fast"] - r["center_fast"] - r["flux_slow"] + r["center_slow"]) / math.sqrt(r["m"]),
            (n, ratio, seed),
        )
    summaries = design(
        "results/threshold-critical-summary.csv",
        ("n", "ratio"),
        product((5, 7, 9, 11, 15, 19, 21), (2, 8, 32)),
        summary=True,
    )
    for (n, ratio), r in summaries.items():
        require(r["m"] == n * n * ratio and r["seeds"] == 32, (n, ratio))
        near(r["controlled"], r["dynamic"] + r["static_controlled"], (n, ratio))
        near(r["isolated_face_large_grid"], 0.539304308606 / math.sqrt(ratio), (n, ratio))


def check_continuum():
    by_rate = {}
    for name, grid, eps, target, theta, band, bulk, cutoff, step, growth in (
        ("cos-pilot", (3,), (1e-4, 1e-5, 2.5e-6), "cos", 6, 6, 6, 16, 0.25, 0.03),
        ("cos-refined", (3,), (1e-5,), "cos", 8, 12, 8, 10, 0.125, 0.015),
        ("cos-space", (3,), (2.5e-6,), "cos", 8, 24, 8, 10, 0.125, 0.015),
        ("cos-time", (3,), (2.5e-6,), "cos", 8, 24, 8, 10, 0.0625, 0.0075),
        ("cos-epsilon", (3,), (1e-5, 6.25e-7), "cos", 8, 24, 8, 10, 0.125, 0.015),
        ("cos-angular", (3,), (2.5e-6,), "cos", 12, 48, 10, 10, 0.125, 0.015),
        ("cos-cutoff", (3,), (2.5e-6,), "cos", 8, 24, 8, 5, 0.125, 0.015),
        ("cos-fine", (3,), (2.5e-6, 6.25e-7), "cos", 12, 64, 10, 6, 0.0625, 0.0075),
        ("cos-grid-pilot", (5, 7, 9, 11), (1e-5,), "cos", 4, 6, 6, 16, 0.25, 0.03),
        ("cos-grid-refined", (5, 7, 9, 11), (2.5e-6,), "cos", 8, 16, 8, 10, 0.2, 0.025),
        ("coupled-constant", (3,), (1e-5,), "constant", 8, 8, 6, 16, 0.125, 0.02),
    ):
        rows = design(
            f"results/nonlinear-{name}.csv", ("n", "tau", "epsilon"), product(grid, (0.5, 2), eps)
        )
        for (n, tau, e), r in rows.items():
            k = (n, tau, e)
            target_name = "constant" if target == "constant" else "1+cos"
            pair = by_rate.setdefault((f"nonlinear-{name}", n, target_name, e, ""), {})
            pair[tau] = r["scaled_shift"]
            actual = tuple(
                r[f]
                for f in (
                    "target",
                    "theta_order",
                    "band_order",
                    "bulk_order",
                    "cutoff",
                    "step",
                    "growth",
                )
            )
            require(
                actual == (target, theta, band, bulk, cutoff, step, growth) and r["band_width"] == 8, k
            )
            near(
                r["scaled_shift"],
                n * n * (r["Y"] - r["Z"] - r["projection"]) / e,
                k,
                tol=1.0e-15 * n * n / e,
            )
            require(0 <= r["excluded_mass"] <= 1 and 0 <= r["locked_mass"] <= 1, k)
    for name, eps, orders in (
        ("nonlinear-constant", (0.01, 0.0025, 0.000625, 0.00015625, 0.0000390625), (12, 24, 48)),
        ("nonlinear-constant-fine", (1e-5, 2.5e-6, 6.25e-7), (24, 48)),
    ):
        rows = design(
            f"results/{name}.csv",
            ("n", "tau", "epsilon", "order"),
            product((3, 5, 7, 9, 11), (0.5, 2.0), eps, orders),
        )
        for (n, tau, e, order), r in rows.items():
            by_rate.setdefault((name, n, "constant", e, order), {})[tau] = r["scaled_shift"]
            near(
                r["scaled_shift"],
                n * n * (r["Y"] - r["Z"] * r["train"]) / e,
                (n, tau, e, order),
                tol=5e-8,
            )
            near(r["train"], 1, (n, tau, e, order), tol=2e-13)
            require(0 <= r["absorbed"] <= 1 and 0 <= r["captured"] <= 1, (n, tau, e, order))

    summaries = design(
        "results/nonlinear-continuum-summary.csv",
        ("cohort", "n", "target", "epsilon", "constant_order"),
        by_rate,
        summary=True,
    )
    require(len(summaries) == 126, "incomplete paired continuum summaries")
    model = {
        (r["n"], float(r["tau"]), r["target"]): r["constant_formula"] or r["single"]
        for r in records("results/kink_projection.csv", summary=True)
    }
    for k, r in summaries.items():
        _, n, target, _, _ = k
        for tau, label in ((0.5, "slow"), (2.0, "fast")):
            near(r[label], by_rate[k][tau], (k, tau))
            near(r[f"{label}_reference"], model[n, tau, target], (k, tau))
        near(r["paired"], r["fast"] - r["slow"], k)
        near(r["paired_reference"], r["fast_reference"] - r["slow_reference"], k)
        near(r["paired_gap"], r["paired"] - r["paired_reference"], k)
        near(r["paired_gap_ppm"], 1e6 * r["paired_gap"] / r["paired_reference"], k)


def digests():
    files = [
        *R.rglob("*.csv"),
        *R.rglob("*.png"),
        *R.rglob("*.npz"),
        *ROOT.glob("*reference.csv"),
        *ROOT.glob("refinement_legacy_*.csv"),
    ]
    return "".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}\n"
        for p in sorted(set(files))
    )


def solver_checks():
    import numpy as np

    for stem, widths, seeds in (
        ("kernel_drift", WIDTHS, 12),
        ("kernel_drift_refined", (512, 524288), 4),
    ):
        with np.load(R / f"{stem}.npz", allow_pickle=False) as archive:
            for key, values in (
                ("m", widths),
                ("seed", range(seeds)),
                ("time", (0, 1, 4, 16, 64)),
                ("tau", (0.5, 2)),
                ("n", (3, 5)),
            ):
                np.testing.assert_array_equal(archive[key], values)
            for n in (3, 5):
                leading = (seeds, len(widths), 2, 5)
                for key, trailing in (
                    ("A", (3, n, n)),
                    ("q", (3, n)),
                    ("energy", (3,)),
                    ("f", (n,)),
                    ("Y", ()),
                ):
                    values = archive[f"{key}_{n}"]
                    require(
                        values.shape == leading + trailing and np.isfinite(values).all(), (stem, n, key)
                    )

    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        lib = tmp / "relu.so"

        def run(*args):
            subprocess.run(list(map(str, args)), check=True, cwd=ROOT)

        run("g++", "-O3", "-std=c++17", "-shared", "-fPIC", "relu_flow.cpp", "-o", lib)
        frozen = tmp / "frozen"
        frozen.mkdir()
        for name in ("sweep.py", "validate.py"):
            shutil.copy(ROOT / "frozen" / name, frozen / name)
        run(
            "g++",
            "-O3",
            "-std=c++17",
            "-shared",
            "-fPIC",
            "frozen/frozen.cpp",
            "-o",
            frozen / "libfrozen.so",
        )
        run(sys.executable, frozen / "validate.py")
        for check in (
            "kernel-check.py",
            "static_validate.py",
            "static_activation_check.py",
            "kernel_drift_check.py",
            "antisymmetric_sliding_check.py",
            "frozen/smooth_quad_check.py",
            "gaussian_transfer_check.py",
            "smooth_theorem_check.py",
            "proof_audit_check.py",
            "boundary_transport_check.py",
        ):
            run(sys.executable, check)
        particles = tmp / "nonlinear-particles.so"
        run("g++", "-O3", "-std=c++17", "-shared", "-fPIC", "nonlinear_particles.cpp", "-o", particles)
        run(sys.executable, "nonlinear_particles_check.py", "--library", particles)
        gl = tmp / "gaussian-kink.so"
        run("g++", "-O3", "-std=c++17", "-shared", "-fPIC", "gaussian_kink.cpp", "-o", gl)
        run(sys.executable, "gaussian_kink_check.py", "--library", gl, "--output", tmp / "faces.csv")
        for check in ("leaky_check.py", "antisymmetric_check.py"):
            run(sys.executable, check, "--library", lib)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    checks = {
        "1A": check_frozen,
        "1B": check_activations,
        "1C": check_static,
        "1D": check_mirrors,
        "1E": check_refinement,
        "2": check_boundary,
    }
    parser.add_argument(
        "--phase", choices=checks, help="inspect one named phase during a production run"
    )
    parser.add_argument(
        "--solvers", action="store_true", help="add small independent solver and quadrature comparisons"
    )
    manifest = parser.add_mutually_exclusive_group()
    manifest.add_argument(
        "--write-inventory",
        action="store_true",
        help="create the SHA-256 inventory after a full design audit",
    )
    manifest.add_argument(
        "--replication",
        action="store_true",
        help="check a newly regenerated archive without comparing byte hashes",
    )
    parser.add_argument(
        "--release", type=Path, default=os.environ.get("CIRCLE_PREDECESSOR"), help="also verify original run SHA-256 and trajectory joins"
    )
    args = parser.parse_args()
    if args.release:
        check_release(args.release)
    if args.phase and args.write_inventory:
        parser.error("inventory creation requires a complete archive")
    for phase, check in checks.items():
        if not args.phase or args.phase == phase:
            check()
            print(f"{phase} design and identities passed", flush=True)
    if args.solvers:
        solver_checks()
    if not args.phase:
        design("predecessor_reference.csv", ("n",), [(n,) for n in (3, 5, 7, 9, 11)])
        for name in ("refinement_legacy_summary.csv", "refinement_legacy_controlled.csv"):
            require(len(records(name, summary=True)) == 12, name)
        for name in ("frozen-diagnostics.png", "phase-one.png", "coefficient-check.png"):
            require(
                (R / name).read_bytes().startswith(bytes.fromhex("89504e470d0a1a0a")),
                f"missing PNG: {name}",
            )
        unseen = {p.resolve() for p in R.rglob("*.csv")} - CHECKED_FILES
        require(not unseen, f"new CSVs lack design or summary checks: {sorted(map(str, unseen))}")
        inventory = ROOT / "archive.sha256"
        if args.write_inventory:
            inventory.write_text(digests())
        elif not args.replication:
            require(inventory.read_text() == digests(), "archive SHA-256 inventory mismatch")
        print("Full numerical archive checked.")
