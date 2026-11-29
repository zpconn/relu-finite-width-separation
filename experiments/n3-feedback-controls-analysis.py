"""Train mean-zero initial-data corrections and audit their out-of-family precision."""
import argparse
import csv
import importlib
from pathlib import Path

import numpy as np
from scipy.stats import t

features = importlib.import_module("n3-feedback-controls")
WIDTHS = np.array(features.WIDTHS)
PAIR = np.array(features.PAIR)
WEIGHTS = np.array([-1., 2.])
COHORTS = ("original12", "development64", "validation32")
SOURCES = ("n3_step_ladder.csv", "n3-width-independent.csv", "n3-width-holdout.csv")
METHODS = ("baseline", "tied_gram", "pooled_gram", "archived", "tied_gram_archived")


def read_csv(path):
    with path.open(newline="") as source:
        return list(csv.DictReader(source))


def write_csv(path, rows):
    with path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def records(source):
    data = {}
    for row in read_csv(source):
        if row["target"] != "1+cos" or row["stop"] != "tight" or float(row["step"]) != 1/128:
            continue
        key = int(row["seed"]), int(row["m"]), float(row["tau"])
        if key in data:
            raise ValueError(f"Duplicate record {key}")
        data[key] = row
    return data


def moment_linear(moment, tau):
    """First static row perturbation 9 (dq - b dA[0,:]) A^-1 y in the even basis."""
    mu = features.moments()
    A = mu[:3] + tau * mu[3:6]
    A = np.array([[A[0], A[1]], [A[1], A[2]]])
    q = mu[6] + tau * mu[8]
    dA = moment[:2] + tau * moment[3:5]
    dq = moment[6:8] + tau * moment[8:10]
    return 9 * (dq - q / A[0, 0] * dA) @ np.linalg.solve(A, [1., 1/np.sqrt(2)])


def by_family(rows, moment, widths):
    seeds = sorted({key[0] for key in rows})
    n, w = len(seeds), len(widths)
    gram = np.zeros((n, w, 10))
    outcomes = np.zeros((n, w, 15))
    archived = np.zeros((n, w, 2, 3))
    max_linear_error = 0.
    for i, seed in enumerate(seeds):
        for j, m in enumerate(widths):
            gram[i, j] = moment[seed, m]
            for k, tau in enumerate((.5, 2.)):
                row = rows[seed, m, tau]
                linear = float(row["linear_control"])
                max_linear_error = max(max_linear_error, abs(linear - moment_linear(gram[i, j], tau)))
                archived[i, j, k] = (np.sqrt(m)*linear, m*float(row["quadratic_control"]),
                                       m**.25*(float(row["flux"]) - float(row["finite_center"])))
                radial = 9*np.sqrt(m)*float(row["radial"])
                shells = 9*np.sqrt(m)*np.array([float(row[f"radial_{b}"]) for b in range(12)])
                full = float(row["adjusted"])
                outcomes[i, j] += (-1 if k == 0 else 1) * np.r_[full, radial, full-radial, shells]
    if max_linear_error > 1e-10:
        raise AssertionError(f"reconstructed linear control differs by {max_linear_error}")
    if np.max(abs(outcomes[:, :, 3:].sum(axis=2) - outcomes[:, :, 1])) > 1e-11:
        raise AssertionError("shells do not sum to radius")
    pair_index = [list(widths).index(m) for m in PAIR]
    signed_outcomes = np.einsum("w,swd->sd", WEIGHTS, outcomes[:, pair_index, :])
    signed_gram = np.einsum("w,swd->sd", WEIGHTS, gram[:, pair_index, :])
    return dict(seeds=np.array(seeds), outcomes=signed_outcomes, gram=signed_gram,
                archived=archived[:, pair_index].reshape(n, -1), max_error=max_linear_error,
                widths=widths, all_gram=gram, all_full=outcomes[:, :, 0])


def ridge(X, y):
    # Center for training the free intercept; apply coefficients to exact mean-zero X.
    scale = X.std(axis=0)
    X = (X-X.mean(axis=0))/scale
    cov = X.T@X/len(y) + .25*np.eye(X.shape[1])
    return np.linalg.solve(cov, X.T@(y-y.mean())/len(y))/scale


def predictors(block, method):
    if method == "archived":
        return block["archived"]
    if method == "tied_gram_archived":
        return np.column_stack((block["gram"], block["archived"]))
    return block["gram"]


def fit(block, method, use):
    if method == "pooled_gram":
        gram = block["all_gram"][use]
        y = block["all_full"][use]
        scale = np.sqrt(block["widths"])
        # Separate free intercept per width, common response derivative per unscaled moment.
        X = (gram-gram.mean(axis=0))*scale[None, :, None]
        y = (y-y.mean(axis=0))*scale[None, :]
        return ridge(X.reshape(-1, X.shape[-1]), y.ravel())
    return ridge(predictors(block, method)[use], block["outcomes"][use, 0])


def evaluate(blocks, method):
    development = blocks[1]
    if method == "baseline":
        return [np.zeros(len(b["seeds"])) for b in blocks]
    train = np.ones(len(development["seeds"]), dtype=bool)
    beta = fit(development, method, train)
    pred = [predictors(b, method)@beta for b in blocks]
    for fold in range(8):
        test = (development["seeds"]-36) % 8 == fold
        pred[1][test] = predictors(development, method)[test]@fit(development, method, ~test)
    return pred


def welch(a,b):
    estimate = a.mean()-b.mean()
    sa, sb = a.var(ddof=1)/len(a), b.var(ddof=1)/len(b)
    se = np.sqrt(sa+sb)
    dof = (sa+sb)**2/(sa*sa/(len(a)-1) + sb*sb/(len(b)-1))
    half = t.ppf(.975, dof)*se
    return estimate, se, estimate-half, estimate+half


def analysis(directory):
    moments = {(int(row["seed"]), int(row["m"])): np.array([float(row[k]) for k in features.NAMES])
               for row in read_csv(directory / "n3-feedback-controls-moments.csv")}
    blocks = [by_family(records(directory / file), moments, widths)
              for file, widths in zip(SOURCES, (WIDTHS, WIDTHS, PAIR))]
    summaries, decomposition = [], []
    seed_summary = {(i, seed): dict(cohort=name, seed=seed, full=y[0], radial=y[1], controlled_tangent=y[2])
                    for i, (name, block) in enumerate(zip(COHORTS, blocks))
                    for seed, y in zip(block["seeds"], block["outcomes"])}
    bootstrap = {}
    rng = np.random.default_rng(83115)
    for i in (0, 2):
        n = len(blocks[i]["seeds"])
        bootstrap[i] = rng.integers(n, size=(10000, n))
    for method in METHODS:
        predicted = evaluate(blocks, method)
        for i, (cohort, block, correction) in enumerate(zip(COHORTS, blocks, predicted)):
            y = block["outcomes"][:, 0]
            n = len(y)
            residual = y-correction
            sd = residual.std(ddof=1)
            half = t.ppf(.975, n-1)*sd/np.sqrt(n)
            for seed, value in zip(block["seeds"], correction):
                seed_summary[i,seed][f"correction_{method}"] = value
            ratio_lo, ratio_hi = "", ""
            point_lo, point_hi = residual.mean()-half, residual.mean()+half
            if i in bootstrap:
                ratio = residual[bootstrap[i]].std(axis=1)/y[bootstrap[i]].std(axis=1)
                ratio_lo, ratio_hi = np.quantile(ratio, [.025, .975])
            elif method != "baseline":
                # Different folds share training data; give only empirical cross-fit spread.
                point_lo, point_hi = "", ""
            summaries.append(dict(cohort=cohort, method=method, seeds=n, estimate=residual.mean(),
                                  mean_correction=correction.mean(), sd=sd, sd_ratio=sd/y.std(ddof=1),
                                  sd_ratio_lo=ratio_lo, sd_ratio_hi=ratio_hi, empirical_sd_over_sqrt_n=sd/np.sqrt(n),
                                  lo=point_lo, hi=point_hi,
                                  max_linear_reconstruction_error=block["max_error"]))
    old, development = blocks[:2]
    components = dict(full=[0], radial=[1], controlled_tangent=[2], radius_lt_1over64=list(range(3,7)),
                      radius_1over64_to_1over2=list(range(7,12)), radius_ge_1over2=list(range(12,15)))
    components.update({f"radial_{i}": [3+i] for i in range(12)})
    for component, index in components.items():
        a = old["outcomes"][:, index].sum(axis=1)
        b = development["outcomes"][:, index].sum(axis=1)
        estimate, se, lo, hi = welch(a,b)
        decomposition.append(dict(component=component, original12=a.mean(), development64=b.mean(),
                                  difference=estimate, se=se, lo=lo, hi=hi))
    write_csv(directory/"n3-feedback-controls-summary.csv", summaries)
    write_csv(directory/"n3-feedback-controls-families.csv", list(seed_summary.values()))
    write_csv(directory/"n3-feedback-controls-decomposition.csv", decomposition)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path("results-next"))
    analysis(parser.parse_args().directory)
