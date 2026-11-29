"""Seed-cluster GLS on measured finite-network coefficient curves, including out-of-sample forecasts."""
import argparse
import csv
from pathlib import Path

import numpy as np


def paired_table(path, step, target, metric):
    table = {}
    with open(path, newline='') as stream:
        for row in csv.DictReader(stream):
            if row['stop'] != 'tight' or float(row['step']) != step or row['target'] != target:
                continue
            m, seed = int(row['m']), int(row['seed'])
            rates = table.setdefault((seed, m), {})
            tau = float(row['tau'])
            if tau in rates:
                raise ValueError(f'Duplicate {path}: {seed}, {m}, {tau}')
            if metric == 'radial':
                value = 9*np.sqrt(m)*float(row['radial'])
            elif metric == 'tangent':
                value = float(row['adjusted']) - 9*np.sqrt(m)*float(row['radial'])
            elif metric == 'full':
                value = float(row['adjusted'])
            else:
                raise ValueError(metric)
            rates[tau] = value
    widths = sorted({m for _, m in table})
    seeds = sorted({s for s, _ in table})
    return np.array(widths), seeds, np.array([[table[s, m][2.]-table[s, m][.5] for m in widths]
                                               for s in seeds])


def mean_draws(matrix, rng, count):
    ids = rng.integers(len(matrix), size=(count, len(matrix)))
    return np.vstack((matrix.mean(axis=0), matrix[ids].mean(axis=1)))


def features(m, model, mref, gamma=None):
    x = np.sqrt(mref/m)
    terms = [np.ones_like(m)]
    if model == 'inverse_root':
        terms.append(x)
    elif model == 'free_power':
        terms.append((mref/m)**gamma)
    elif model == 'quadratic':
        terms.extend((x, x*x))
    elif model == 'log_only':
        terms.append(x*np.log(m))
    elif model == 'log_linear':
        terms.extend((x, x*np.log(m/mref)))
    elif model == 'annular_log':
        terms.append(x)
    else:
        raise ValueError(model)
    return np.stack(terms, axis=-1)


def fitted_model(draws, m, model, log_coefficient, hold_width):
    grid = np.arange(.035, 1.801, .005) if model == 'free_power' else [0.]
    x = 1/np.sqrt(m)
    known = log_coefficient*x*np.log(1/x) if model == 'annular_log' else np.zeros_like(x)
    y = draws-known
    cov = np.cov(draws[1:], rowvar=False)
    precision = np.linalg.inv(cov)
    estimates = np.full(len(y), np.inf)
    best = np.empty((len(y), 3))
    best_resid = None
    for g in grid:
        X = features(m, model, m[0], g)
        at_future = features(np.array([hold_width], dtype=float), model, m[0], g)[0]
        A = np.linalg.solve(X.T@precision@X, X.T@precision)
        params = y@A.T
        residuals = y-params@X.T
        chi = np.einsum('ij,ij->i', residuals@precision, residuals)
        wins = chi < estimates
        if wins[0]:
            best_resid = residuals[0].copy()
        best[wins, 0] = params[wins, 0]
        best[wins, 1] = params[wins]@at_future
        best[wins, 2] = g
        estimates[wins] = chi[wins]
    if model == 'annular_log':
        best[:, 1] += log_coefficient*np.log(np.sqrt(hold_width))/np.sqrt(hold_width)
    return best, estimates[0], best_resid, np.sqrt(np.diag(cov))


def save(path, rows):
    with path.open('w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


def study(folder, target='1+cos', draws=1999):
    independent = folder/'n3-width-independent.csv'
    ladder = folder/'n3_step_ladder.csv'
    hold_width = 2**27
    with (folder/'n3-radial-log.csv').open() as stream:
        logterm = next(r for r in csv.DictReader(stream) if r['target']==target and r['rate']=='paired')
    models, residuals, cells = [], [], []
    for metric, lkey in [('full', 'total'), ('radial', 'sagitta'), ('tangent', 'tangent')]:
        m, seeds, main = paired_table(independent, 1/128, target, metric)
        m0, ids0, mid = paired_table(ladder, 1/128, target, metric)
        m1, ids1, fine = paired_table(ladder, 1/256, target, metric)
        if (len(seeds)!=64 or ids0 != list(range(24,36)) or ids0!=ids1
                or list(m)!=[2**p for p in (17,19,21,23,25)] or np.any(m != m0) or np.any(m!=m1)):
            raise ValueError('Incomplete or mismatched cohort')
        rng = np.random.default_rng(952527)
        initial = mean_draws(main, rng, draws)
        last_step = mean_draws(fine-mid, rng, draws)
        for extrap, mult in [('h128', 0.), ('h256', 1.), ('h0_linear', 2.)]:
            sample = initial+mult*last_step
            for i,mv in enumerate(m):
                ci = np.quantile(sample[1:,i], [.025,.975])
                cells.append(dict(metric=metric,step=extrap,m=mv,mean=sample[0,i],lo=ci[0],hi=ci[1]))
            for start in range(4):
                widths = m[start:]
                for model in ('inverse_root','free_power','quadratic','log_only','log_linear','annular_log'):
                    p = 3 if model in ('free_power','quadratic','log_linear') else 2
                    if len(widths)<p:
                        continue
                    fits, chi, resid, sd = fitted_model(sample[:,start:], widths, model,
                                                        float(logterm[lkey]), hold_width)
                    ci, forecast_ci, gamma_ci = np.quantile(fits[1:], [.025,.975], axis=0).T
                    label = dict(metric=metric,step=extrap,min_m=widths[0],model=model)
                    models.append(dict(**label,nwidth=len(widths),dof=len(widths)-p,
                                       intercept=fits[0,0],lo=ci[0],hi=ci[1],chi2=chi,
                                       gamma=fits[0,2] if model=='free_power' else '',
                                       gamma_lo=gamma_ci[0] if model=='free_power' else '',
                                       gamma_hi=gamma_ci[1] if model=='free_power' else '',
                                       forecast_m=hold_width,forecast=fits[0,1],
                                       forecast_lo=forecast_ci[0],forecast_hi=forecast_ci[1]))
                    residuals.extend(dict(**label,m=mv,resid=r,mean_se=err,
                                          standardized=r/err) for mv,r,err in zip(widths,resid,sd))
    save(folder/'n3-width-models.csv',models)
    save(folder/'n3-width-residuals.csv',residuals)
    save(folder/'n3-width-means.csv',cells)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--folder',type=Path,default=Path('results-next'))
    study(parser.parse_args().folder)
