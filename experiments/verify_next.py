"""Verify the next-phase archive without rerunning production. Use --solvers for independent numerical checks."""

import argparse
import csv
import binascii
import hashlib
from itertools import product
import math
import os
from pathlib import Path
import statistics
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
NEXT = ROOT / "results-next"
BASE = ROOT / "results"
SEEN = set()
GRIDS = (3, 5, 7, 9, 11)
WIDTHS = tuple(2**j for j in (17, 19, 21, 23, 25))
RATES = (0.5, 2.0)
TARGETS = ("1+cos", "constant")
STOPS = ("primary", "tight")
LABELS = {
    "target",
    "stop",
    "model",
    "law",
    "test",
    "step",
    "tau",
    "width",
    "rate",
    "metric",
    "status",
    "section",
    "method",
    "quantity",
    "source",
    "component",
    "comparison",
    "selection",
    "interval",
    "functional",
    "indices",
    "filename",
    "sha256",
    "cohort",
    "scheme",
    "stage",
    "time",
    "compatible",
    "primary_pass",
    "sensitivity_pass",
    "point_rounds_like_reference",
    "sensitivity_rounds_like_reference",
}
OPTIONAL_FIELDS = {
    "critical-tail-audit": {"replay_abs_difference"},
    "critical-tail-audit-refined": {"replay_abs_difference"},
    "critical-tail-audit-refinement-summary": {
        key + suffix
        for key in ("late_plus_grid", "actual_minus_prescribed", "frozen_total", "moving_remainder")
        for suffix in ("_lo", "_hi")
    },
    "n3-feedback-controls-summary": {"sd_ratio_lo", "sd_ratio_hi", "lo", "hi"},
    "n3-joint-fits": {
        "bootstrap_gof_p",
        "gamma",
        "gamma_lo",
        "gamma_hi",
        "gamma_edge_mass",
        "log_amplitude",
        "log_amplitude_lo",
        "log_amplitude_hi",
    },
    "n3-log-constant-check": {"log_divided_difference"},
    "n3-width-models": {"gamma", "gamma_lo", "gamma_hi"},
    "n3-2b-endpoint-bounds": {"m", "tau", "rms", "minimum_gap"},
    "n3-historical-precision-decomposition": {"se", "lo", "hi"},
    "n3_event_comparison": {"event_128_minus_32"},
    "n3_event_multiface": {"indices"},
    "n3_step_ratios": {"lo", "hi"},
}
OPTIONAL_FIELDS["n3-joint-2b-refits"] = OPTIONAL_FIELDS["n3-joint-fits"]
BRIDGE_LAWS = ("mirrored", "constant", "nonconstant", "constant_first", "full")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def near(a, b, atol=8e-11, rtol=2e-10):
    require(math.isclose(a, b, abs_tol=atol, rel_tol=rtol), f"{a} differs from {b}")


def read(path):
    with path.open(newline="") as f:
        reader = csv.DictReader(f)
        require(reader.fieldnames and len(set(reader.fieldnames)) == len(reader.fieldnames), path)
        out = []
        for i, row in enumerate(reader, 2):
            data = {}
            for k, v in row.items():
                require(k is not None and v is not None, (path, i, "ragged row"))
                if v == "":
                    require(
                        path.parent != NEXT or k in OPTIONAL_FIELDS.get(path.stem, ()),
                        (path, i, k, "unexpected empty field"),
                    )
                    data[k] = ""
                    continue
                try:
                    val = float(v)
                except ValueError:
                    require(k in LABELS, (path, i, k, v))
                    val = v
                else:
                    require(math.isfinite(val), (path, i, k, v))
                data[k] = val
            out.append(data)
    require(out, (path, "empty file"))
    return out


def keyed(stem, columns, expected):
    path = NEXT / (stem + ".csv")
    data = read(path)
    SEEN.add(path)
    rows = {tuple(r[k] for k in columns): r for r in data}
    require(len(rows) == len(data), (path, "duplicate key"))
    if expected is not None:
        ex = set(expected)
        missing, extra = ex - rows.keys(), rows.keys() - ex
        require(
            not missing and not extra, (path, len(rows), len(ex), list(missing)[:3], list(extra)[:3])
        )
    return rows


def bridge():
    fields = ("n", "law", "level", "scramble")
    raw = keyed("gaussian-bridge", fields, product(GRIDS, BRIDGE_LAWS, (8, 10, 12), range(8)))
    fine = keyed("gaussian-bridge-refined", fields, product(GRIDS, BRIDGE_LAWS, (8,), range(4)))
    archived = {
        (r["n"], r["log_size"], r["scramble"]): r for r in read(BASE / "gaussian-kink-iid-refined.csv")
    }
    for data, h in ((raw, 0.0175), (fine, 0.00875)):
        for (n, law, level, seed), r in data.items():
            require(r["samples"] == (1 if law == "mirrored" else 2 ** (level + 1)), (n, law, level))
            near(r["h"], h)
            near(r["kappa"], r["fast_weighted"] - r["slow_weighted"])
            near(r["weight_change"], r["kappa"] - r["unweighted"])
            require(r["slow_contacts"] >= 0 and r["fast_contacts"] >= 0, (n, law, "contact"))
            if law == "full":
                require(r["ambiguous_draws"] == 0, (n, seed))
                if data is raw:
                    near(r["kappa"], archived[n, level, seed]["kappa"])
    model = keyed("gaussian-bridge-summary", ("n",), [(n,) for n in GRIDS])
    for (n,), r in model.items():
        near(r["lift"], r["ac_contribution"] + r["dc_contribution"])
        for field, law in (
            ("dc_only", "constant"),
            ("ac_only", "nonconstant"),
            ("dc_first", "constant_first"),
            ("full", "full"),
        ):
            near(r[field], sum(raw[n, law, 12, s]["kappa"] for s in range(8)) / 8)
        for k in ("slow", "fast"):
            near(r[k + "_contacts_ratio"], r[k + "_contacts_full"] / r[k + "_contacts_mirror"])
    data = keyed(
        "gaussian-bridge-contacts",
        ("n", "m", "seed", "h", "law", "tau"),
        [
            *product(GRIDS, (131072, 524288), range(24), (0.25,), ("full",), RATES),
            *product(GRIDS, (524288,), range(4), (0.0625,), ("mirrored", "full"), RATES),
        ],
    )
    for (n, m, s, h, law, tau), r in data.items():
        near(r["scaled_contacts"], r["contacts"] / math.sqrt(m))
        require(r["rms"] <= 1.01e-10 and 0 <= r["inward"] <= r["contacts"] <= n * m, (n, m, s, tau))
        require(0 <= r["final_flips"] <= r["contacts"], (n, m, s, tau))
    summary = keyed(
        "gaussian-bridge-contact-summary",
        ("n", "m", "h", "tau"),
        [
            (n, m, h, tau)
            for n, tau in product(GRIDS, RATES)
            for m, h in ((131072, 0.25), (524288, 0.25), (524288, 0.0625))
        ],
    )
    original = {
        (r["n"], r["m"], r["seed"], r["tau"]): r["ever_flipped_faces"] / math.sqrt(r["m"])
        for r in read(BASE / "1d/antisymmetric_runs.csv")
        if r["target"] == "1+cos"
    }
    for (n, m, h, tau), r in summary.items():
        ns = int(r["seeds"])
        require(ns == (24 if h == 0.25 else 4), (n, m, h, tau))
        a = sum(data[n, m, s, h, "full", tau]["scaled_contacts"] for s in range(ns)) / ns
        b = (
            sum(
                (
                    original[n, m, s, tau]
                    if h == 0.25
                    else data[n, m, s, h, "mirrored", tau]["scaled_contacts"]
                )
                for s in range(ns)
            )
            / ns
        )
        near(r["gap"], a - b)
        near(r["ratio"], a / b)
    softplus = keyed("gaussian-bridge-softplus", ("n",), [(n,) for n in (3, 5, 7)])
    for r in softplus.values():
        near(r["benchmark"], 1 / 32)
        require(r["benchmark_in_interval"] == int(r["ratio_lo"] <= 1 / 32 <= r["ratio_hi"]), r)
        require(r["zero_in_signed_interval"] == int(r["signed_lo"] <= 0 <= r["signed_hi"]), r)


def trajectory_table(name, widths, seeds, steps, targets, tol=1e-10, stops=STOPS):
    cols = ("n", "m", "seed", "step", "target", "tau", "stop")
    rows = keyed(name, cols, product((3,), widths, seeds, steps, targets, RATES, stops))
    for (n, m, s, h, target, tau, stop), r in rows.items():
        near(r["Y"], r["radial"] + r["tangent"])
        near(r["radial"], sum(r[f"radial_{i}"] for i in range(12)))
        err = [r[f"grid_error{i}"] for i in range(3)]
        near(r["rms"], math.sqrt(sum(v * v for v in err) / 3), 1e-12)
        near(r["terminal_projection"], r["Z"] * sum(err) / 3)
        near(
            r["adjusted"],
            math.sqrt(m) * (9 * (r["Y"] - r["Z"]) - r["linear_control"] - r["quadratic_control"])
            - r["flux"]
            + r["finite_center"],
            atol=1.0e-10,
        )
        if stop == "tight" and "primary" in stops:
            require(r["time"] >= rows[n, m, s, h, target, tau, "primary"]["time"], (m, s, h))
        bound = tol * (0.001 if stop == "tight" else 1.0)
        require(0 < r["time"] <= 1027 and r["rms"] <= tol * 1.000001, (name, m, s, h, stop, r["rms"]))
        require(r["rms"] <= bound * 1.000001 or r["time"] == 1027, (name, m, s, h, stop, r["rms"]))
        if "near_pairs" in r:
            require(
                0 <= r["near_pairs"] <= m / 2 and r["offset_pairs"] == 0 and r["cutoff"] > 0,
                (name, m, s),
            )
    return rows


def steps():
    raw = trajectory_table("n3_step_ladder", WIDTHS, range(24, 36), (1 / 64, 1 / 128, 1 / 256), TARGETS)
    trajectory_table("n3_step_substeps", (2**23, 2**25), range(24, 27), (1 / 512, 1 / 1024), ("1+cos",))
    cols = ("m", "seed", "step", "target", "tau")
    ref = keyed("n3_step_reference", cols, product((2**17,), range(24, 27), (1 / 256,), TARGETS, RATES))
    for (m, s, h, target, tau), r in ref.items():
        near(raw[3, m, s, h, target, tau, "primary"]["Y"], r["Y"], atol=1e-10)
        near(r["adjusted"], r["scaled_static_adjusted"] - r["flux"] + r["finite_center"])
    replay = keyed(
        "n3_step_replay",
        cols,
        [
            *ref,
            *product((2**23, 2**25), range(24, 36), (1 / 64,), TARGETS, RATES),
            *product((2**23,), range(24, 30), (1 / 256,), TARGETS, RATES),
        ],
    )
    for r in replay.values():
        require(abs(r["mean_diff"]) < 1e-11 and abs(r["adjusted_diff"]) < 1e-6, r)
    checked = keyed(
        "n3_step_check",
        ("m", "step", "tau", "target"),
        [
            (m, h, tau, target)
            for m, target in product((512, 8192, 131072), TARGETS)
            for h, tau in ((0.25, 0.5), (0.125, 2.0))
        ],
    )
    for r in checked.values():
        for k in ("max_parameter_error", "mean_error", "radial_error", "shell_error"):
            require(r[k] < 4e-12, (k, r[k]))
    widths = (*WIDTHS, "8M32M_intercept")
    metrics = (
        "coarse",
        "middle",
        "fine",
        "fine_minus_coarse",
        "fine_radial_coefficient",
        "first_increment",
        "second_increment",
        "first_order_departure",
        "linear_zero_minus_coarse",
        "linear_zero_step",
        "projection_correction_fine",
        "tight_minus_primary_coarse",
        "tight_minus_primary_fine",
        "tight_minus_primary_middle",
    )
    summary = keyed(
        "n3_step_summary",
        ("width", "target", "tau", "metric"),
        product(widths, TARGETS, (*RATES, "paired"), metrics),
    )
    for (m, target, tau, metric), r in summary.items():
        require(r["n_seeds"] == 12 and r["lo"] <= r["mean"] <= r["hi"], (m, target, tau, metric))
        if tau == "paired":
            near(
                r["mean"],
                summary[m, target, 2, metric]["mean"] - summary[m, target, 0.5, metric]["mean"],
                atol=1e-9,
            )
    keyed("n3_step_ratios", ("width", "target"), product(widths, TARGETS))

    substep = keyed(
        "n3_step_substep_summary",
        ("width", "metric"),
        product(
            (2**23, 2**25, "8M32M_intercept"),
            (
                "1_1024_minus_1_512",
                "1_1024_minus_1_64",
                "1_1024_minus_forecast",
                "1_512_minus_1_256",
                "linear_zero_minus_1_64",
            ),
        ),
    )
    for r in substep.values():
        require(r["n_seeds"] == 3 and r["lo"] <= r["mean"] <= r["hi"], r)


def events():
    cols = ("m", "seed", "step", "tau")
    original = keyed(
        "n3_event_finite",
        cols,
        product((2**17, 2**19, 2**23, 2**25), range(24, 27), (0.125, 0.0625, 0.03125), RATES),
    )
    fine = keyed(
        "n3_event_fine", cols, product((2**17, 2**23, 2**25), (24,), (0.015625, 0.0078125), RATES)
    )
    extra = keyed("n3_event_holdout", cols, product((2**23, 2**25), range(27, 36), (0.03125,), RATES))
    width_holdout = keyed(
        "n3-width-holdout-event", cols, product((2**25, 2**27), range(100, 106), (0.03125,), RATES)
    )
    stream_event = keyed(
        "n3-width-537m-event", cols, product((2**25, 2**27, 2**29), range(132, 138), (0.03125,), RATES)
    )
    for (m, s, h, tau), r in (original | fine | extra | width_holdout | stream_event).items():
        require(r["n"] == 3 and r["target"] == "1+cos" and r["release"] == 0, (m, s, tau))
        require(r["rms"] <= 1.01e-12 and r["time"] <= r["horizon"], (m, s, h, tau))
        near(r["motion_scaled"], 9 * math.sqrt(m) * (r["Y"] - r["Z_emp"]))
        near(r["projected_scaled"], r["motion_scaled"] + 9 * math.sqrt(m) * r["projection"], atol=3e-10)
        require(0 <= r["multiple_face_neurons"] <= r["distinct_face_neurons"] <= m, (m, s, h, tau))
    keyed("n3_event_comparison", ("m", "seed"), product((2**17, 2**19, 2**23, 2**25), range(24, 27)))

    hold = keyed("n3_event_holdout_analysis", ("seed",), [(s,) for s in range(24, 36)])
    for r in hold.values():
        near(r["event_correction"], 2 * r["correction_32m"] - r["correction_8m"])
        near(r["event_intercept"], r["old_intercept"] + r["event_correction"])
    audit = keyed(
        "n3_event_audit",
        ("m", "seed", "target", "tau", "release", "stop"),
        [
            (m, s, target, tau, rel, stop)
            for m, s, target, tau in product((2**19, 2**23, 2**25), (24, 25), TARGETS, RATES)
            for rel, stop in ((0, "primary"), (0, "continued"), (1, "primary"), (2, "primary"))
        ],
    )
    for (m, s, target, tau, rel, stop), r in audit.items():
        require(r["n"] == 3 and r["step"] == 1 / 32, (m, s, target, tau))
        require(0 <= r["multiple_face_neurons"] <= r["distinct_face_neurons"] <= m, (m, s, target, tau))
        for k in ("multi", "origin"):
            require(abs(r[k + "_signed"]) <= r[k + "_absolute"] + 1e-13, (k, r))

    multi = keyed(
        "n3_event_multiface",
        ("n", "target", "m", "seed", "tau"),
        product((3,), ("1+cos",), (2**23, 2**25), range(24, 36), RATES),
    )
    for k, r in multi.items():
        ids = r["indices"]
        parsed = [] if ids == "" else (str(ids).split() if isinstance(ids, str) else [ids])
        require(len(parsed) == len(set(parsed)) == r["selected_pairs"], k)
        require(all(0 <= float(i) < r["m"] / 2 and float(i).is_integer() for i in parsed), k)
        near(r["projected_pair_motion"] - r["pair_one_face_control"], r["uncontrolled_pair_motion"])
        require(abs(r["projected_pair_motion"]) <= r["absolute_pair_motion"] + 1e-12, k)

    audit_summary = keyed(
        "n3_event_audit_summary",
        ("m", "seed", "target"),
        product((2**19, 2**23, 2**25), (24, 25), TARGETS),
    )
    for r in audit_summary.values():
        require(abs(r["multi_motion"]) <= r["multi_absolute"] + 1e-11, r)
        require(abs(r["origin_motion"]) <= r["origin_absolute"] + 1e-11, r)
    multi_summary = keyed("n3_event_multiface_summary", ("seed",), [(s,) for s in range(24, 36)])
    for r in multi_summary.values():
        for k in ("motion", "one_face", "excess"):
            near(r[k + "_intercept"], 2 * r[k + "_32m"] - r[k + "_8m"])
        near(r["excess_intercept"], r["motion_intercept"] - r["one_face_intercept"])


def curvature():
    widths = tuple(2**i for i in (15, 17, 19, 21, 23))
    shared = range(24, 36)
    independent = range(1000, 1256)
    steps = (1 / 64, 1 / 128, 1 / 256)
    extra = trajectory_table("n3-curvature-step-extension", widths[:1], shared, steps, ("1+cos",))
    primary = trajectory_table("n3-curvature-independent", widths, independent, (1 / 128,), ("1+cos",))
    ladder = (
        keyed(
            "n3_step_ladder",
            ("n", "m", "seed", "step", "target", "tau", "stop"),
            product((3,), WIDTHS, shared, steps, TARGETS, RATES, STOPS),
        )
        | extra
    )
    labels = ("primary_estimator", "tight_minus_primary_stop", "h128_minus_h64", "h256_minus_h128")
    table = keyed("n3-curvature-summary", ("source", "start_m"), product(labels, widths[:3]))

    def contrast(rows, m, seed, h, stop):
        def pair(w):
            return (
                rows[3, w, seed, h, "1+cos", 2.0, stop]["adjusted"]
                - rows[3, w, seed, h, "1+cos", 0.5, stop]["adjusted"]
            )

        return pair(m) - 3 * pair(4 * m) + 2 * pair(16 * m)

    all_values = {}
    for (src, m), r in table.items():
        seeds = independent if src in labels[:2] else shared
        require((r["mid_m"], r["end_m"], r["seeds"]) == (4 * m, 16 * m, len(seeds)), (src, m))
        if src in labels[:2]:
            vals = [contrast(primary, m, s, 1 / 128, "tight") for s in seeds]
            if src == labels[1]:
                vals = [v - contrast(primary, m, s, 1 / 128, "primary") for s, v in zip(seeds, vals)]
        else:
            h = 1 / 128 if src == labels[2] else 1 / 256
            vals = [
                contrast(ladder, m, s, h, "tight") - contrast(ladder, m, s, 2 * h, "tight")
                for s in seeds
            ]
        near(r["D"], statistics.mean(vals))
        near(r["D_se"], statistics.stdev(vals) / math.sqrt(len(seeds)))
        near(r["max_abs_seed_D"], max(map(abs, vals)))
        scale = -2 * math.sqrt(m) / math.log(2)
        near(r["L"], r["D"] * scale)
        near(r["L_se"], -r["D_se"] * scale)
        if src == labels[0]:
            all_values[m] = [scale * v for v in vals]
    pairs = keyed(
        "n3-curvature-comparisons",
        ("start_m_first", "start_m_second"),
        [(i, j) for i in widths[:3] for j in widths[:3] if i < j],
    )
    for (i, j), r in pairs.items():
        diffs = [b - a for a, b in zip(all_values[i], all_values[j])]
        near(r["L_difference"], statistics.mean(diffs))
        near(r["correlation"], statistics.correlation(all_values[i], all_values[j]))
    joint = keyed("n3-curvature-joint", ("seeds", "triples"), [(256, 3)])[(256, 3)]
    means = [statistics.mean(vals) for vals in zip(*all_values.values())]
    near(joint["equal_L"], statistics.mean(means))
    near(joint["equal_L_se"], statistics.stdev(means) / 16)
    near(joint["F"], joint["T2"] * 253 / (3 * 255))
    require(joint["df1"] == 3 and joint["df2"] == 253 and joint["bootstrap_draws"] == 19999, joint)


def check_gls(mw, mod, means, K, row, log_coefficient):
    m = mw[0]

    def product_sum(x, y):
        return math.fsum(a * b for a, b in zip(x, y))

    def factor(K):
        L = [[0.0] * len(K) for _ in K]
        for i in range(len(K)):
            for j in range(i + 1):
                v = K[i][j] - product_sum(L[i][:j], L[j][:j])
                L[i][j] = math.sqrt(v) if i == j else v / L[j][j]
        return L

    def forward(L, y):
        out = []
        for i, v in enumerate(y):
            out.append((v - product_sum(out, L[i])) / L[i][i])
        return out

    L = factor(K)
    base = [math.sqrt(m / w) for w in mw]
    x = [[1.0] * len(mw), base]
    if mod == "log_only":
        x[1] = [b * math.log(math.sqrt(w)) for b, w in zip(base, mw)]
    if mod == "free_power":
        x[1] = [(m / w) ** row["gamma"] for w in mw]
    if mod in ("log_linear", "log_linear_quadratic"):
        x.append([b * math.log(math.sqrt(w / m)) for b, w in zip(base, mw)])
    if mod in ("quadratic", "log_linear_quadratic"):
        x.append([b * b for b in base])
    cols = [forward(L, v) for v in x]
    response = forward(
        L,
        [
            means[w]
            - (log_coefficient * math.log(math.sqrt(w)) / math.sqrt(w) if mod == "annular_log" else 0.0)
            for w in mw
        ],
    )
    if mod == "free_power":
        constant = cols[0]
        normalizer = product_sum(constant, constant)

        def centered(col):
            scale = product_sum(col, constant) / normalizer
            return [v - scale * c for v, c in zip(col, constant)]

        yr = centered(response)

        def profile(gamma):
            z = centered(forward(L, [(m / w) ** gamma for w in mw]))
            return product_sum(yr, z) ** 2 / product_sum(z, z)

        best = max(range(7, 361), key=lambda k: profile(k / 200)) / 200
        near(row["gamma"], best, atol=1e-12)
    C = factor([[product_sum(u, v) for v in cols] for u in cols])
    rhs = forward(C, [product_sum(v, response) for v in cols])
    beta = [0.0] * len(C)
    for j in reversed(range(len(C))):
        beta[j] = (rhs[j] - sum(C[i][j] * beta[i] for i in range(j + 1, len(C)))) / C[j][j]
    near(row["intercept"], beta[0], atol=6e-8)
    chi = sum((v - product_sum([col[i] for col in cols], beta)) ** 2 for i, v in enumerate(response))
    near(row["chi2"], chi, atol=2e-7, rtol=1e-6)


def joint_width():
    ws = tuple(2**i for i in range(15, 30, 2))
    schemes = ("heun", "corrected", "physical_low")
    family_values = {m: {} for m in ws}
    for name, h in (
        ("n3-curvature-independent", 1 / 128),
        ("n3-width-independent", 1 / 128),
        ("n3-width-holdout", 1 / 128),
        ("n3-width-537m", 1 / 256),
    ):
        for row in read(NEXT / (name + ".csv")):
            if row["target"] == "1+cos" and row["stop"] == "tight" and row["step"] == h:
                copy = family_values[row["m"]].setdefault(row["seed"], {})
                require(row["tau"] not in copy, (name, row["seed"], row["m"]))
                copy[row["tau"]] = row["adjusted"]
    cells = keyed("n3-joint-widths", ("scheme", "m"), product(schemes, ws))
    cov = keyed("n3-joint-covariance", ("scheme", "m", "other_m"), product(schemes, ws, ws))
    pars = {
        "inverse_root": 2,
        "quadratic": 3,
        "free_power": 3,
        "log_only": 2,
        "log_linear": 3,
        "annular_log": 2,
        "log_linear_quadratic": 4,
    }
    keys = [
        (sc, m, model)
        for sc, m, model in product(schemes, ws[:-1], pars)
        if len(ws) - ws.index(m) >= pars[model]
    ]
    fits = keyed("n3-joint-fits", ("scheme", "min_m", "model"), keys)
    residuals = keyed(
        "n3-joint-residuals",
        ("scheme", "min_m", "model", "m"),
        [(*key, m) for key in keys for m in ws if m >= key[1]],
    )
    for (sc, m), r in cells.items():
        pool = family_values[m]
        require(r["amplitude_families"] == len(pool), (sc, m))
        observed = statistics.mean(r[2.0] - r[0.5] for r in pool.values())
        near(r["mean"], observed + r["time_correction"])
        near(r["se"] ** 2, cov[sc, m, m]["covariance"], atol=1e-15)
    for (sc, m, k), r in cov.items():
        near(r["covariance"], cov[sc, k, m]["covariance"], atol=1e-15)
        near(r["correlation"], r["covariance"] / cells[sc, m]["se"] / cells[sc, k]["se"])
    log_coefficient = next(
        r["total"]
        for r in read(NEXT / "n3-radial-log.csv")
        if r["rate"] == "paired" and r["target"] == "1+cos"
    )
    for (sc, lo, model), r in fits.items():
        widths = ws[ws.index(lo) :]
        check_gls(
            widths,
            model,
            {m: cells[sc, m]["mean"] for m in widths},
            [[cov[sc, i, j]["covariance"] for j in widths] for i in widths],
            r,
            log_coefficient,
        )
        require(
            r["parameters"] == pars[model]
            and r["nwidth"] == len(widths)
            and r["dof"] == len(widths) - pars[model],
            (sc, lo, model),
        )
        require((r["bootstrap_gof_p"] == "") == (r["dof"] == 0), (sc, lo, model))
        require((r["gamma"] != "") == (model == "free_power"), (sc, lo, model))
        require(
            (r["log_amplitude"] != "") == (model in ("log_linear", "log_linear_quadratic")),
            (sc, lo, model),
        )
        # Whiten the archived residual by an independent scalar Cholesky decomposition.
        tri = [[0.0] * len(widths) for _ in widths]
        z = []
        for i, m in enumerate(widths):
            for j in range(i + 1):
                val = cov[sc, m, widths[j]]["covariance"] - sum(tri[i][k] * tri[j][k] for k in range(j))
                tri[i][j] = math.sqrt(val) if i == j else val / tri[j][j]
            err = residuals[sc, lo, model, m]
            near(err["standardized"], err["residual"] / cells[sc, m]["se"])
            z.append((err["residual"] - sum(tri[i][k] * z[k] for k in range(i))) / tri[i][i])
        near(r["chi2"], sum(t * t for t in z), rtol=4e-9)

    for stem, target in (("n3-joint-holdout-537m", 2**29), ("n3-joint-forecast-2b", 2**31)):
        eligible = [
            (m, model)
            for m, model in product(ws, pars)
            if sum(m <= w < target for w in ws) >= pars[model]
        ]
        forecast = keyed(stem, ("min_m", "model"), eligible)
        for (m, mod), r in forecast.items():
            require(
                r["training_widths"] == sum(m <= w < target for w in ws)
                and r["target_m"] == target
                and r["se"] >= 0,
                (stem, m, mod),
            )
            if target == 2**29:
                near(r["observed"], cells["corrected", target]["mean"])
                near(r["difference"], r["observed"] - r["predicted"])
                continue
            # Recover the reported one-width-ahead forecast from the fitted last two means.
            fitted = fits["corrected", m, mod]
            a = fitted["intercept"]
            mu1, mu2 = [
                cells["corrected", w]["mean"] - residuals["corrected", m, mod, w]["residual"]
                for w in ws[-2:]
            ]
            if mod == "free_power":
                pred = a + (mu2 - a) * 4 ** (-fitted["gamma"])
            elif mod == "log_only":
                pred = a + (mu2 - a) * 0.5 * math.log(target) / math.log(target / 4)
            else:
                if mod == "annular_log":
                    coef = next(
                        row["total"]
                        for row in read(NEXT / "n3-radial-log.csv")
                        if row["rate"] == "paired" and row["target"] == "1+cos"
                    )
                else:
                    coef = fitted["log_amplitude"] or 0.0

                def log_part(w):
                    return coef * math.log(math.sqrt(w)) / math.sqrt(w)

                v1 = mu1 - a - log_part(target / 16)
                v2 = mu2 - a - log_part(target / 4)
                remainder = (
                    0.75 * v2 - 0.125 * v1 if mod in ("quadratic", "log_linear_quadratic") else 0.5 * v2
                )
                pred = a + log_part(target) + remainder
            near(pred, r["predicted"], atol=1e-9)
    dropped = keyed("n3-joint-quadratic-deletions", ("omitted_m",), [(m,) for m in ws[1:]])
    for (m,), r in dropped.items():
        require(0 <= r["bootstrap_gof_p"] <= 1 and r["lo"] <= r["hi"], m)

    gap_labels = (
        "published_minus_reference",
        "historical_time_step",
        "historical_minus_independent_at_original_widths",
        "original_widths_minus_largest_widths",
        "remaining_high_width_extrapolation",
        "independent_original_width_intercept",
        "independent_high_width_intercept",
    )
    gap = keyed("n3-gap-decomposition", ("quantity",), [(name,) for name in gap_labels])
    old_event = read(NEXT / "n3_event_holdout_analysis.csv")
    original = statistics.mean(r["old_intercept"] for r in old_event)
    event = statistics.mean(r["event_intercept"] for r in old_event)
    low = 2 * cells["corrected", 2**25]["mean"] - cells["corrected", 2**23]["mean"]
    high = 2 * cells["corrected", 2**29]["mean"] - cells["corrected", 2**27]["mean"]
    for label, exp in zip(
        gap_labels,
        (
            original - 1.3047150202,
            original - event,
            event - low,
            low - high,
            high - 1.3047150202,
            low,
            high,
        ),
    ):
        near(gap[label,]["estimate"], exp, atol=1e-11)


def high_width(forecasts_only=False):
    ws = (2**27, 2**29, 2**31)
    log_coefficient = next(
        r["total"]
        for r in read(NEXT / "n3-radial-log.csv")
        if r["target"] == "1+cos" and r["rate"] == "paired"
    )

    def log_basis(m):
        return math.log(math.sqrt(m)) / math.sqrt(m)

    def paired(raw, widths, seeds, h):
        return [
            [
                raw[3, m, s, h, "1+cos", 2.0, "tight"]["adjusted"]
                - raw[3, m, s, h, "1+cos", 0.5, "tight"]["adjusted"]
                for m in widths
            ]
            for s in seeds
        ]

    def metric(rows, weights, offset=0):
        return [sum(v * w for v, w in zip(r, weights)) + offset for r in rows]

    def verify_estimate(r, parts):
        variance = [statistics.variance(col) / len(col) for col in parts]
        near(r["estimate"], sum(statistics.mean(col) for col in parts))
        near(r["se"], math.sqrt(sum(variance)), atol=1e-14)
        near(
            r["df"],
            sum(variance) ** 2 / sum(v**2 / (len(col) - 1) for v, col in zip(variance, parts)),
            atol=2e-6,
        )
        near(r["lo"] + r["hi"], 2 * r["estimate"])

    old_ws = tuple(m // 4 for m in ws)
    old_seeds = range(132, 196)
    old = trajectory_table("n3-width-537m", old_ws, old_seeds, (1 / 256,), ("1+cos",), stops=("tight",))
    old_values = paired(old, old_ws, old_seeds, 1 / 256)
    forecast = {
        "two_widths": (0, -0.5, 1.5),
        "two_widths_annular": (0, -0.5, 1.5),
        "three_widths_log_linear": (0.25, -1.25, 2),
        "three_widths_quadratic": (0.125, -0.875, 1.75),
    }
    forecast_offset = log_coefficient * (
        log_basis(ws[-1]) + 0.5 * log_basis(old_ws[1]) - 1.5 * log_basis(old_ws[2])
    )
    forecast_values = {
        k: metric(old_values, w, forecast_offset if k == "two_widths_annular" else 0)
        for k, w in forecast.items()
    }
    rows = keyed("n3-2b-forecasts", ("model",), [(k,) for k in forecast])
    for (model,), r in rows.items():
        require(r["m"] == ws[-1] and r["physical_step"] == 1 / 256 and r["seeds"] == 64, model)
        verify_estimate(r, [forecast_values[model]])
    if forecasts_only:
        return
    families = {}
    observations = {}
    for suffix, denom, count in (("", 256, 64), ("-h512", 512, 8), ("-h1024", 1024, 4)):
        seeds = range(196, 196 + count)
        raw = trajectory_table(
            "n3-width-2b" + suffix, ws, seeds, (1 / denom,), ("1+cos",), stops=("tight",)
        )
        families[denom] = paired(raw, ws, seeds, 1 / denom)
        observations.update({(denom, s, m, tau): r for (_, m, s, _, _, tau, _), r in raw.items()})
    bkeys = [(h, s, "endpoint", m, tau) for h, s, m, tau in observations]
    hs = sorted({(h, s) for h, s, _, _ in observations})
    bkeys.extend((h, s, "three_widths_log_linear", "", "") for h, s in hs)
    tails = keyed("n3-2b-endpoint-bounds", ("h", "seed", "quantity", "m", "tau"), bkeys)
    single = math.exp(-0.5) * math.erfc(1 / math.sqrt(2)) / 12
    for (h, s, m, tau), obs in observations.items():
        row = tails[h, s, "endpoint", m, tau]
        near(row["rms"], obs["rms"], atol=1e-18)
        d = math.sqrt(1027 * max(1, tau) * 0.75)
        gap = tau * 0.64 / 3 * (single / 2 - 25 * (d + 1) ** 2 / m)
        near(row["minimum_gap"], gap)
        path = obs["rms"] * math.sqrt(max(1, tau) / gap)
        require(path < 1, (h, s, m, tau))
        near(row["absolute_tail_bound"], 9 / math.pi * (2 * math.sqrt(m) + d + 1) * path, atol=1e-13)
    for h, s in hs:
        row = tails[h, s, "three_widths_log_linear", "", ""]
        near(
            row["absolute_tail_bound"],
            sum(
                w * tails[h, s, "endpoint", m, tau]["absolute_tail_bound"]
                for m, w in zip(ws, (1, 4, 4))
                for tau in RATES
            ),
            atol=1e-13,
        )
        require(row["rms"] == row["minimum_gap"] == "", (h, s))
    reductions = trajectory_table(
        "n3-width-2b-reductions", (2**31,), range(196, 198), (1 / 256,), ("1+cos",), stops=("tight",)
    )
    delta = keyed(
        "n3-2b-reduction-differences", ("m", "seed", "tau"), product((ws[-1],), range(196, 198), RATES)
    )
    for (m, s, tau), r in delta.items():
        primary = observations[256, s, m, tau]
        rerun = reductions[3, m, s, 1 / 256, "1+cos", tau, "tight"]
        near(r["population_delta"], 9 * math.sqrt(m) * (rerun["Y"] - primary["Y"]), atol=1e-12)
        near(r["adjusted_delta"], rerun["adjusted"] - primary["adjusted"], atol=1e-12)
        near(
            r["corrected_delta"],
            r["adjusted_delta"]
            - 9 * math.sqrt(m) * (rerun["terminal_projection"] - primary["terminal_projection"]),
            atol=1e-12,
        )
    funcs = {m: tuple(w == m for w in ws) for m in ws}
    funcs.update(two_width=(0, -1, 2), free_annular=(1, -4, 4))
    term = keyed(
        "n3-2b-termination", ("step", "functional"), product((1 / 256, 1 / 512, 1 / 1024), funcs)
    )
    for (h, func), r in term.items():
        d = round(1 / h)
        weights_ = funcs[func]
        seeds = sorted({s for hh, s in hs if hh == d})
        used = [
            obs for (hh, _, m, tau), obs in observations.items() if hh == d and weights_[ws.index(m)]
        ]
        require(r["endpoints"] == len(used) and r["seeds"] == len(seeds), (h, func))
        require(
            r["cap_endpoints"] == sum(row["time"] == 1027 for row in used)
            and r["above_tol"] == sum(row["rms"] > 1e-13 for row in used),
            (h, func),
        )
        near(r["max_rms"], max(row["rms"] for row in used), atol=1e-18)
        projected = [
            sum(
                w
                * 9
                * math.sqrt(m)
                * (
                    observations[d, s, m, 2.0]["terminal_projection"]
                    - observations[d, s, m, 0.5]["terminal_projection"]
                )
                for w, m in zip(weights_, ws)
            )
            for s in seeds
        ]
        near(r["paired_mean"], statistics.mean(metric(families[d], weights_)))
        near(r["correction"], -statistics.mean(projected), atol=1e-13)
        near(r["projection_corrected_mean"], r["paired_mean"] + r["correction"])
    weights = {
        "two_widths": (0, -1, 2),
        "two_widths_annular": (0, -1, 2),
        "three_widths_log_linear": (1, -4, 4),
        "three_widths_quadratic": (1 / 3, -2, 8 / 3),
    }
    weights.update({f"direct_{m}": tuple(float(w == m) for w in ws) for m in ws})
    schemes = (
        "h256",
        "h512_minus_h256",
        "h1024_minus_h512",
        "linearity_residual",
        "h0_from_h512",
        "h0_from_h1024",
    )
    cals = keyed("n3-2b-calibration", ("model", "scheme"), product(weights, schemes))
    for mod, w in weights.items():
        offset = (
            -log_coefficient * (2 * log_basis(ws[2]) - log_basis(ws[1]))
            if mod == "two_widths_annular"
            else 0.0
        )
        base, fine, finest = (metric(families[h], w, offset) for h in (256, 512, 1024))
        d1 = [b - a for a, b in zip(base, fine)]
        d2 = [b - a for a, b in zip(fine, finest)]
        parts = [
            [base],
            [d1],
            [d2],
            [[2 * b - a for a, b in zip(d1, d2)]],
            [[v / 8 + 2 * d for v, d in zip(base, d1)], [7 * v / 8 for v in base[8:]]],
            [
                [v / 16 + d / 2 + 2 * e for v, d, e in zip(base, d1, d2)],
                [v / 16 + d / 2 for v, d in zip(base[4:8], d1[4:])],
                [7 * v / 8 for v in base[8:]],
            ],
        ]
        for scheme, segments in zip(schemes, parts):
            verify_estimate(cals[mod, scheme], segments)
    valid = keyed("n3-2b-forecast-validation", ("model",), [(k,) for k in forecast])
    direct = [r[-1] for r in families[256]]
    for (mod,), r in valid.items():
        near(r["observed"], statistics.mean(direct))
        near(r["forecast"], rows[mod,]["estimate"])
        verify_estimate(r, [direct, [-v for v in forecast_values[mod]]])

    prospect = {(r["min_m"], r["model"]): r for r in read(NEXT / "n3-joint-forecast-2b.csv")}
    joint = keyed(
        "n3-joint-2b-comparison",
        ("min_m", "model", "scheme"),
        [(*k, scheme) for k in prospect for scheme in ("h0_from_h512", "h0_from_h1024")],
    )
    for (lo, model, scheme), r in joint.items():
        require(r["training_families"] == 416 and r["test_families"] == 64, (lo, model))
        near(r["observed"], cals[f"direct_{ws[-1]}", scheme]["estimate"])
        near(r["predicted"], prospect[lo, model]["predicted"])
        near(r["difference"], r["observed"] - r["predicted"])

    # Independent GLS checks for the secondary nine-width fit, using the archived selected free exponent.
    nine = tuple(2**p for p in range(15, 32, 2))
    rates = ("h0_from_h512", "h0_from_h1024")
    pre = {r["m"]: r for r in read(NEXT / "n3-joint-widths.csv") if r["scheme"] == "corrected"}
    post = keyed("n3-joint-2b-refit-widths", ("scheme", "m"), product(rates, nine))
    matrix = keyed(
        "n3-joint-2b-refit-covariance", ("scheme", "m", "other_m"), product(rates, nine, nine)
    )
    for (scheme, m), r in post.items():
        n0 = pre[m]["amplitude_families"] if m in pre else 0
        n1 = 64 if m in ws else 0
        require(r["amplitude_families"] == n0 + n1, (scheme, m))
        means = ([n0 * pre[m]["mean"]] if n0 else []) + (
            [n1 * cals[f"direct_{int(m)}", scheme]["estimate"]] if n1 else []
        )
        near(r["mean"], sum(means) / (n0 + n1))
        near(r["se"] ** 2, matrix[scheme, m, m]["covariance"], atol=1e-15)
    for (scheme, m, k), r in matrix.items():
        near(r["covariance"], matrix[scheme, k, m]["covariance"], atol=1e-15)
        near(r["correlation"], r["covariance"] / post[scheme, m]["se"] / post[scheme, k]["se"])
    pars = {
        "inverse_root": 2,
        "quadratic": 3,
        "free_power": 3,
        "log_only": 2,
        "log_linear": 3,
        "annular_log": 2,
        "log_linear_quadratic": 4,
    }
    fit = keyed(
        "n3-joint-2b-refits",
        ("scheme", "min_m", "model"),
        [
            (k, m, mod)
            for k, m, mod in product(rates, nine[:7], pars)
            if len(nine) - nine.index(m) > pars[mod]
        ],
    )

    for (scheme, m, mod), row in fit.items():
        mw = nine[nine.index(m) :]
        check_gls(
            mw,
            mod,
            {w: post[scheme, w]["mean"] for w in mw},
            [[matrix[scheme, i, j]["covariance"] for j in mw] for i in mw],
            row,
            log_coefficient,
        )
        require(
            row["dof"] == len(mw) - pars[mod] and 0 <= row["bootstrap_gof_p"] <= 1, (scheme, m, mod)
        )
    reference = 1.3047150202
    gate = keyed("n3-2b-gate", ("reference", "relative_margin"), [(reference, 0.0005)])[
        reference, 0.0005
    ]
    finer = cals["three_widths_log_linear", "h0_from_h1024"]
    coarse = cals["three_widths_log_linear", "h0_from_h512"]
    defect = cals["three_widths_log_linear", "linearity_residual"]
    near(gate["primary"], finer["estimate"])
    near(gate["primary_lo"], finer["lo"])
    near(gate["primary_hi"], finer["hi"])
    near(gate["union_lo"], min(finer["lo"], coarse["lo"]))
    near(gate["union_hi"], max(finer["hi"], coarse["hi"]))
    near(gate["lower_margin"], reference * (1 - 0.0005))
    near(gate["upper_margin"], reference * (1 + 0.0005))
    near(gate["step_defect"], max(abs(defect["lo"]), abs(defect["hi"])) / 3.0)
    max_delta = max(abs(r[k]) for r in delta.values() for k in ("adjusted_delta", "corrected_delta"))
    near(gate["arithmetic_sensitivity"], 18 * 7.75 * max_delta, atol=1e-13)

    def xbound(denom, s):
        return tails[denom, s, "three_widths_log_linear", "", ""]["absolute_tail_bound"]

    def weighted_bound(hmax):
        gain = 2 if hmax == 512 else 1
        value = sum(
            abs(1 / 64 - (gain / 8 if s < 204 else 0)) * xbound(256, s) for s in range(196, 260)
        )
        value += sum(
            abs(gain / 8 - (0.5 if hmax == 1024 and s < 200 else 0)) * xbound(512, s)
            for s in range(196, 204)
        )
        if hmax == 1024:
            value += sum(0.5 * xbound(1024, s) for s in range(196, 200))
        return value

    defect_tail = (
        sum(xbound(256, s) + 3 * xbound(512, s) + 2 * xbound(1024, s) for s in range(196, 200)) / 12
    )
    near(
        gate["conditional_residual"],
        max(weighted_bound(512), weighted_bound(1024)) + defect_tail,
        atol=1e-13,
    )
    sensitivity = gate["step_defect"] + gate["conditional_residual"] + gate["arithmetic_sensitivity"]
    near(gate["sensitivity_lo"], gate["union_lo"] - sensitivity)
    near(gate["sensitivity_hi"], gate["union_hi"] + sensitivity)
    for name in ("primary", "sensitivity"):
        passes = (
            gate["lower_margin"]
            <= gate[name + "_lo"]
            <= reference
            <= gate[name + "_hi"]
            <= gate["upper_margin"]
        )
        require(gate[name + "_pass"] == str(passes), name)
    require(
        gate["point_rounds_like_reference"]
        == str(format(gate["primary"], ".3g") == format(reference, ".3g")),
        gate,
    )
    require(
        gate["sensitivity_rounds_like_reference"]
        == str(
            format(gate["sensitivity_lo"], ".3g")
            == format(reference, ".3g")
            == format(gate["sensitivity_hi"], ".3g")
        ),
        gate,
    )


def historical():
    widths = (2**23, 2**25)
    seeds = range(2000, 2512)
    raw = trajectory_table(
        "n3-historical-precision", widths, seeds, (1 / 128,), ("1+cos",), stops=("tight",)
    )
    families = keyed("n3-historical-precision-families", ("seed",), [(s,) for s in seeds])
    for (s,), r in families.items():
        for m, field in zip(widths, ("F_8m", "F_32m")):
            near(
                r[field],
                raw[3, m, s, 1 / 128, "1+cos", 2.0, "tight"]["adjusted"]
                - raw[3, m, s, 1 / 128, "1+cos", 0.5, "tight"]["adjusted"],
            )
        near(r["two_width"], 2 * r["F_32m"] - r["F_8m"])
    small, large, contrasts = (
        [r[field] for r in families.values()] for field in ("F_8m", "F_32m", "two_width")
    )
    old = read(NEXT / "n3_event_holdout_analysis.csv")

    def avg(field):
        return statistics.mean(r[field] for r in old)

    primary = {
        k: avg(v)
        for k, v in (("historical_heun64", "old_intercept"), ("historical_event", "event_intercept"))
    }
    ref = 1.3047150202
    heun = statistics.mean(contrasts)
    raw_ref = {
        (r["m"], r["seed"], r["tau"], r["step"]): r
        for f in ("n3_step_ladder", "n3-width-holdout")
        for r in read(NEXT / (f + ".csv"))
        if r["target"] == "1+cos" and r["stop"] == "tight"
    }
    events = {
        (r["m"], r["seed"], r["tau"], r["step"]): r
        for f in ("n3_event_finite", "n3_event_holdout", "n3-width-holdout-event", "n3_event_fine")
        for r in read(NEXT / (f + ".csv"))
    }

    def shift(m, s, h):
        def copy(tau):
            r = events[m, s, tau, h]
            return r["Y"] + r["projection"] - raw_ref[m, s, tau, 1 / 128]["Y"]

        return 9 * math.sqrt(m) * (copy(2.0) - copy(0.5))

    def half(m, s):
        def pair(h):
            return raw_ref[m, s, 2.0, h]["adjusted"] - raw_ref[m, s, 0.5, h]["adjusted"]

        return 2 * (pair(1 / 256) - pair(1 / 128))

    c1 = statistics.mean(shift(widths[0], s, 1 / 32) for s in range(24, 36))
    c2 = statistics.mean(shift(widths[1], s, 1 / 32) for s in (*range(24, 36), *range(100, 106)))
    correction = 2 * c2 - c1
    result = heun + correction
    refin = statistics.mean(2 * half(widths[1], s) - half(widths[0], s) for s in range(24, 36))
    fine = 2 * (shift(widths[1], 24, 1 / 128) - shift(widths[1], 24, 1 / 32)) - (
        shift(widths[0], 24, 1 / 128) - shift(widths[0], 24, 1 / 32)
    )
    primary.update(
        published_minus_reference=primary["historical_heun64"] - ref,
        historical_time_step=primary["historical_heun64"] - primary["historical_event"],
        historical_sampling_difference=primary["historical_event"] - result,
        population_extrapolation_bias=result - ref,
        fresh_mean_8m_heun128=statistics.mean(small),
        fresh_mean_32m_heun128=statistics.mean(large),
        fresh_width_sample_covariance=statistics.covariance(small, large),
        fresh_width_sample_correlation=statistics.correlation(small, large),
        fresh_two_width_heun128=heun,
        event_correction_8m=c1,
        event_correction_32m=c2,
        two_width_event_correction=correction,
        corrected_mean_8m=statistics.mean(small) + c1,
        corrected_mean_32m=statistics.mean(large) + c2,
        corrected_two_width=result,
        two_width_step_halving_correction=refin,
        step_halving_two_width=heun + refin,
        corrected_with_seed24_finer_event=result + fine,
    )
    table = keyed(
        "n3-historical-precision-decomposition",
        ("quantity", "interval"),
        [(k, "stratified_bootstrap") for k in primary]
        + [
            ("fresh_two_width_heun128", "paired_student"),
            ("seed24_event_h128_minus_h32", "single_family"),
        ],
    )
    for (name, method), r in table.items():
        if method == "single_family":
            near(r["estimate"], fine)
            require(all(r[k] == "" for k in ("se", "lo", "hi")), name)
        else:
            near(r["estimate"], primary[name], atol=3e-9)
            require(r["se"] >= 0 and r["lo"] <= r["hi"], name)
        if method == "paired_student":
            near(r["se"], statistics.stdev(contrasts) / math.sqrt(len(seeds)), atol=1e-14)


def width():
    trajectory_table("n3-width-independent", WIDTHS, range(36, 100), (1 / 128,), ("1+cos",))
    trajectory_table("n3-width-holdout", (2**23, 2**25, 2**27), range(100, 132), (1 / 128,), ("1+cos",))
    trajectory_table(
        "n3_step_stream_benchmark", (2**29,), (0,), (1 / 256,), ("1+cos",), stops=("tight",)
    )
    trajectory_table(
        "n3-width-537m",
        (2**25, 2**27, 2**29),
        range(132, 196),
        (1 / 256,),
        ("1+cos",),
        stops=("tight",),
    )
    stream = keyed(
        "n3_step_stream_check",
        ("m", "offset", "chunk", "target", "tau"),
        [
            (m, offset, chunk, t, tau)
            for m, offset, chunk, targets in (
                (131072, 0, 257, TARGETS),
                (131206, 1111, 1009, TARGETS),
                (2**23, 0, 50003, ("1+cos",)),
            )
            for t, tau in product(targets, RATES)
        ],
    )
    for k, r in stream.items():
        require(all(v < 1e-8 for c, v in r.items() if c.endswith("_error")), k)
    metrics = ("full", "radial", "tangent")
    extrap = ("h0_linear", "h128", "h256")
    cells = keyed("n3-width-means", ("metric", "step", "m"), product(metrics, extrap, WIDTHS))
    for m, h in product(WIDTHS, extrap):
        near(
            cells["full", h, m]["mean"],
            cells["radial", h, m]["mean"] + cells["tangent", h, m]["mean"],
            atol=2e-9,
        )
    labels = [
        (k, h, m, model)
        for k, h, m, model in product(
            metrics,
            extrap,
            WIDTHS[:-1],
            ("inverse_root", "quadratic", "free_power", "log_only", "log_linear", "annular_log"),
        )
        if 5 - WIDTHS.index(m) >= (3 if model in ("quadratic", "free_power", "log_linear") else 2)
    ]
    fits = keyed("n3-width-models", ("metric", "step", "min_m", "model"), labels)
    for (metric, h, m, model), r in fits.items():
        require(r["nwidth"] == 5 - WIDTHS.index(m), (metric, h, m, model))
    residuals = keyed(
        "n3-width-residuals",
        ("metric", "step", "min_m", "model", "m"),
        [(*row, m) for row in labels for m in WIDTHS if m >= row[2]],
    )
    for r in residuals.values():
        near(r["standardized"], r["resid"] / r["mean_se"])
    radial = keyed("n3-radial-log", ("target", "rate"), product(TARGETS, (*RATES, "paired")))
    for (target, rate), r in radial.items():
        near(r["sagitta"], r["bulk"] + r["face_sagitta"])
        near(r["total"], r["sagitta"] + r["tangent"])
    keyed(
        "n3-log-constant-check",
        ("order", "level", "rate"),
        product((16, 32, 48), range(14), (*RATES, "paired")),
    )

    forecast = keyed(
        "n3-134m-forecast-validation",
        ("model", "min_m"),
        [(row[-1], row[2]) for row in labels if row[0] == "full" and row[1] == "h128"],
    )
    for k, r in forecast.items():
        require(r["m"] == 2**27 and r["seeds"] == 32, k)
        near(r["difference"], r["observed"] - r["predicted"])
        require((r["compatible"] == "True") == (r["lo"] <= 0 <= r["hi"]), k)
    cohort = keyed("n3-cohort-contrast", ("metric",), [(i,) for i in metrics])
    for k, r in cohort.items():
        require(r["old_n"] == 12 and r["new_n"] == 64 and 0 <= r["perm_p"] <= 1, k)
        near(r["difference"], r["old"] - r["new"])
    for label, ns, ws in (("134m", 32, (2**23, 2**25, 2**27)), ("537m", 64, (2**25, 2**27, 2**29))):
        mods = (
            *[f"direct_{m}" for m in ws],
            "two_widths",
            "two_widths_annular",
            "three_widths_log_linear",
            "three_widths_quadratic",
        )
        keys = [
            (label, scheme, mod)
            for scheme, mod in product(("heun", "event_corrected"), mods)
            if not (
                label == "134m"
                and scheme == "event_corrected"
                and (mod.startswith("three_") or mod == f"direct_{ws[0]}")
            )
        ]
        results = keyed(f"n3-{label}-calibration", ("cohort", "scheme", "model"), keys)
        for (_, scheme, mod), r in results.items():
            require(r["seeds"] == ns and r["step"] == (1 / 128 if label == "134m" else 1 / 256), r)
            if mod == "two_widths":
                a = results[label, scheme, f"direct_{ws[-1]}"]["estimate"]
                b = results[label, scheme, f"direct_{ws[-2]}"]["estimate"]
                near(r["estimate"], 2 * a - b)
    shells = (
        (0.001, 24, 0.25),
        (0.01, 24, 0.25),
        (0.001, 48, 0.25),
        (0.001, 24, 0.125),
        (0.001, 64, 0.0625),
        (0.0003, 96, 0.03125),
    )
    shell = keyed(
        "n3-log-shell",
        ("radius", "band_order", "step", "target", "epsilon_over_radius", "rate"),
        [
            (radius, order, h, t, 0.04 / 2**k, rate)
            for radius, order, h in shells
            for t, k, rate in product(TARGETS, range(10), (*RATES, "paired"))
        ],
    )
    for k, r in shell.items():
        if k[-1] == "paired":
            near(
                r["shell_residue"],
                shell[(*k[:-1], 2.0)]["shell_residue"] - shell[(*k[:-1], 0.5)]["shell_residue"],
            )


def feedback():
    keyed("n3-feedback-controls-moments", ("seed", "m"), product(range(24, 132), WIDTHS))
    groups = {"original12": 12, "development64": 64, "validation32": 32}
    families = keyed(
        "n3-feedback-controls-families",
        ("cohort", "seed"),
        [
            (c, s)
            for c, ids in (
                ("original12", range(24, 36)),
                ("development64", range(36, 100)),
                ("validation32", range(100, 132)),
            )
            for s in ids
        ],
    )
    for k, r in families.items():
        near(r["full"], r["radial"] + r["controlled_tangent"], atol=1e-9)
    summary = keyed(
        "n3-feedback-controls-summary",
        ("cohort", "method"),
        product(groups, ("baseline", "tied_gram", "pooled_gram", "archived", "tied_gram_archived")),
    )
    for (c, method), r in summary.items():
        require(r["seeds"] == groups[c] and r["max_linear_reconstruction_error"] < 2e-13, (c, method))
        near(r["sd_ratio"], r["sd"] / summary[c, "baseline"]["sd"])
    partition = (
        "full",
        "radial",
        "controlled_tangent",
        "radius_lt_1over64",
        "radius_1over64_to_1over2",
        "radius_ge_1over2",
        *[f"radial_{i}" for i in range(12)],
    )
    delta = keyed("n3-feedback-controls-decomposition", ("component",), [(k,) for k in partition])
    for r in delta.values():
        near(r["difference"], r["original12"] - r["development64"])
    for k in ("original12", "development64", "difference"):
        near(delta["full",][k], delta["radial",][k] + delta["controlled_tangent",][k], atol=2e-9)


def predecessor(release=None):
    if release:
        from replay_predecessor import check_inputs

        check_inputs(release / "layer-rates")
    expected = {
        "width-runs": 3216,
        "width-refinement": 90,
        "control-runs": 640,
        "width-summary": 30,
        "width-trends": 5,
        "width-local-exponents": 25,
        "control-summary": 18,
    }
    rows = keyed("predecessor-replay", ("filename",), [(stem + ".csv",) for stem in expected])
    for (name,), r in rows.items():
        require(r["rows"] == expected[Path(name).stem] and len(r["sha256"]) == 64, name)
        if release:
            require(
                hashlib.sha256((release / "layer-rates" / name).read_bytes()).hexdigest()
                == r["sha256"],
                name,
            )
    require(
        rows["width-runs.csv",]["sha256"]
        == "94fc8b8b38da4870f58f848d8eaa2d6a8199f45fc8bc423f635367c11a2d92e7",
        "predecessor width sweep",
    )


def threshold():
    cases = keyed(
        "threshold-necessity", ("ratio",), [(c,) for c in (0.01, 0.1, 0.5, 2, 8, 32, 128, 1024, 65536)]
    )
    for (c,), r in cases.items():
        near(r["paired"], r["fast"] - r["slow"])
        near(r["resolved_face"], 0.539304308606 / math.sqrt(c))
        require(r["scrambles"] == 12 and r["samples_per_scramble"] == 32768, c)
    rows = keyed(
        "threshold-prescribed",
        ("n", "ratio", "tau", "scramble"),
        product((21, 81, 255), (8,), RATES, range(8)),
    )
    for key, r in rows.items():
        require(r["step"] == 0.0625 and r["time"] == 48 and r["point_pairs"] == 2048, key)


def critical_tail():
    grids = (5, 7, 9, 11, 15, 19, 21)
    stages = (4, 12, 28, 60, 124, 252)
    modes = ("target", "even_high", "odd_high")
    refs = {(r["n"], r["ratio"], r["seed"]): r for r in read(BASE / "threshold-critical.csv")}
    groups = {}
    for name, ns, seeds, h in (("", grids, 32, 0.25), ("-refined", (5, 11, 21), 4, 0.0625)):
        raw = keyed("critical-tail-audit" + name, ("n", "ratio", "seed", "tau", "stage"), None)
        expected = set()
        pairs = {}
        for n, ratio, seed in product(ns, (2, 8, 32), range(seeds)):
            family = n, ratio, seed
            ref = refs[family]
            for tau, speed in zip(RATES, ("slow", "fast")):
                key = (*family, tau)
                stop = raw[(*key, "stop")]
                if name == "":
                    near(stop["time"], h * ref["updates_" + speed])
                    near(stop["Y"], ref["Y_" + speed], atol=1e-9)
                    near(stop["rms"], ref["rms_" + speed], atol=1e-9)
                    require(stop["replay_abs_difference"] <= 1e-9, key)
                expected.add((*key, "stop"))
                for i, t in enumerate(stages):
                    if t <= stop["time"]:
                        expected.add((*key, i))
            common = [
                s
                for s in range(len(stages))
                if (*family, 0.5, s) in expected and (*family, 2.0, s) in expected
            ]
            slow_stop, fast_stop = (raw[(*family, tau, "stop")] for tau in RATES)
            for stage in (*common, "stop"):
                slow, fast = (raw[(*family, tau, stage)] for tau in RATES)

                def difference(field):
                    return slow[field] - fast[field]

                alias = difference("alias")
                grid_end = slow_stop["grid_error_n2"] - fast_stop["grid_error_n2"]
                late = slow_stop["alias"] - fast_stop["alias"] - alias
                frozen = sum(difference("frozen_future_" + k) for k in modes)
                shortfall = slow["alpha_limit"] - n * n * (slow_stop["Y"] - fast_stop["Y"])
                near(shortfall, slow["alpha_limit"] - alias - late - grid_end, atol=2e-9)
                if not name:
                    near(shortfall, ref["shortfall"], atol=2e-9)
                pairs[(*family, stage)] = dict(
                    actual_minus_prescribed=alias - difference("prescribed_alias"),
                    late_alias=late,
                    grid_terminal=grid_end,
                    paired_shortfall=shortfall,
                    late_plus_grid=late + grid_end,
                    frozen_total=frozen,
                    moving_remainder=late - frozen - difference("frozen_terminal_adjustment"),
                )
        require(raw.keys() == expected, (name, "critical observation stages"))
        for (n, ratio, seed, tau, stage), r in raw.items():
            require(
                r["m"] == n * n * ratio
                and r["h"] == h
                and 0 <= r["prescribed_time"] <= r["time"] <= r["H"],
                r,
            )
            if stage != "stop":
                near(r["time"], stages[int(stage)])
            near(sum(r["rms_" + k] ** 2 for k in modes), r["rms"] ** 2, atol=3e-13)
            near(r["alias"], n * n * (r["Y"] - 1) - r["grid_error_n2"], atol=1e-9)
            require(
                abs(r["alias_identity_error"]) < 1e-9
                and 0 <= r["gram_rank"] <= n
                and r["prescribed_tail_bound"] >= 0,
                r,
            )
            require((r["replay_abs_difference"] != "") == (not name and stage == "stop"), r)
        groups[name] = pairs
    for name, cohort in groups.items():
        by_stage = {}
        for (n, ratio, seed, stage), r in cohort.items():
            if name:
                old = groups[""][n, ratio, seed, stage]
                r = {k: v - old[k] for k, v in r.items()}
            by_stage.setdefault((n, ratio, stage), []).append(r)
        stem = "critical-tail-audit-" + ("refinement-" if name else "") + "summary"
        summary = keyed(stem, ("n", "ratio", "stage"), by_stage)
        for key, r in summary.items():
            data = by_stage[key]
            require(r["seeds"] == len(data), key)
            for k in data[0].keys() & r.keys():
                near(r[k], sum(row[k] for row in data) / len(data), atol=1e-9)
                if k + "_lo" in r:
                    if len(data) == 1:
                        require(r[k + "_lo"] == r[k + "_hi"] == "", (key, k))
                    else:
                        require(r[k + "_lo"] <= r[k] <= r[k + "_hi"], (key, k))


def publication_figure():
    path = NEXT / "n3-calibration.png"
    data = path.read_bytes()
    require(data[:8] == bytes.fromhex("89504e470d0a1a0a"), path)
    cursor = 8
    chunks = []
    while cursor < len(data):
        length = int.from_bytes(data[cursor : cursor + 4], "big")
        kind = data[cursor + 4 : cursor + 8]
        payload = data[cursor + 8 : cursor + 8 + length]
        crc = data[cursor + 8 + length : cursor + 12 + length]
        require(
            len(payload) == length and binascii.crc32(kind + payload) == int.from_bytes(crc, "big"),
            (path, kind),
        )
        if kind == b"IHDR":
            w, h = struct.unpack(">II", payload[:8])
            require(w >= 800 and h >= 400 and len(payload) == 13 and not chunks, (path, w, h))
        chunks.append(kind)
        cursor += 12 + length
    require(
        chunks[0] == b"IHDR" and chunks[-1] == b"IEND" and b"IDAT" in chunks and cursor == len(data),
        path,
    )
    SEEN.add(path)


def solver_checks():
    with tempfile.TemporaryDirectory() as work:
        temp = Path(work)

        def run(*args):
            subprocess.run(list(map(str, args)), check=True, cwd=ROOT)

        def shared(stem):
            target = temp / (stem + ".so")
            run("g++", "-O3", "-std=c++17", "-shared", "-fPIC", stem + ".cpp", "-o", target)
            return target

        bridge_lib = shared("gaussian_bridge")
        flow = shared("relu_flow")
        fast = shared("n3_step_solver")
        event = shared("n3_event")
        stream = shared("n3_step_stream")
        tail = shared("critical-tail-audit")
        run(sys.executable, "critical-tail-audit-check.py", "--library", tail)
        run(sys.executable, "n3_2b_check.py", "--library", stream, "--indices-only")
        controls = shared("n3-feedback-controls")
        run(sys.executable, "n3-feedback-controls.py", "--library", controls, "--check")
        run(sys.executable, "gaussian_bridge_check.py", "--library", bridge_lib)
        run(
            sys.executable,
            "n3_step_check.py",
            "--library",
            fast,
            "--reference",
            flow,
            "--output",
            temp / "step.csv",
        )
        run(
            sys.executable,
            "n3_step_stream_check.py",
            "--library",
            stream,
            "--output",
            temp / "stream.csv",
        )
        run(sys.executable, "n3_event_check.py", "--library", event)
        run("g++", "-O3", "-std=c++17", "n3_event_origin_check.cpp", "-o", temp / "origin")
        run(temp / "origin")
        print("Independent next-phase solver checks passed.", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    sections = dict(
        bridge=bridge,
        steps=steps,
        events=events,
        width=width,
        high_width=high_width,
        historical=historical,
        joint_width=joint_width,
        curvature=curvature,
        threshold=threshold,
        critical=critical_tail,
        feedback=feedback,
        predecessor=predecessor,
        figure=publication_figure,
    )
    p.add_argument("--section", choices=sections)
    variants = p.add_mutually_exclusive_group()
    variants.add_argument("--write-inventory", action="store_true")
    variants.add_argument(
        "--checkpoint", action="store_true", help="verify the complete released 537M checkpoint"
    )
    variants.add_argument(
        "--replication", action="store_true", help="skip byte comparison on regenerated data"
    )
    p.add_argument(
        "--solvers", action="store_true", help="compile and check the independent numerical solvers"
    )
    p.add_argument(
        "--release", type=Path, default=os.environ.get("CIRCLE_PREDECESSOR"), help="also compare all seven predecessor file hashes to this checkout"
    )
    a = p.parse_args()
    if a.section and a.checkpoint:
        p.error("--checkpoint covers all completed checkpoint sections")
    if a.section and a.write_inventory:
        p.error("full design is required to create the inventory")
    for label, check in sections.items():
        if a.checkpoint and label == "historical":
            continue
        if a.section is None or a.section == label:
            if label == "predecessor":
                check(a.release)
            elif a.checkpoint and label == "high_width":
                high_width(forecasts_only=True)
            else:
                check()
            print(f"{label} numeric designs and identities passed", flush=True)
    if a.solvers:
        solver_checks()
    if not a.section:
        files = SEEN if a.checkpoint else set(NEXT.iterdir())
        require(files == SEEN, ("unregistered/missing data", files - SEEN, SEEN - files))
        manifest = ROOT / "archive-next.sha256"
        hashes = "".join(
            f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(ROOT)}\n"
            for f in sorted(files)
        )
        if a.write_inventory:
            manifest.write_text(hashes)
        elif not a.replication:
            require(manifest.read_text() == hashes, "next-phase artifact hash mismatch")
        print(f"Verified {len(files)} next-phase numerical files.")
