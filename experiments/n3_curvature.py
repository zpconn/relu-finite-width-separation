"""Predeclared three-width curvature contrasts with matched-seed uncertainty."""
import argparse
import csv
from itertools import combinations, product
from pathlib import Path

import numpy as np
from scipy.stats import f, t

from n3_width_models import save


WIDTHS = tuple(2**j for j in (15, 17, 19, 21, 23))
STENCIL = np.array([[1., -3., 2., 0., 0.], [0., 1., -3., 2., 0.], [0., 0., 1., -3., 2.]])
LOG_SCALE = -2*np.sqrt(WIDTHS[:3])/np.log(2)


def checked(path, widths, seeds, steps, subset=False):
    """Check every expected rate and stopping snapshot before taking means."""
    expected = set(product(widths, seeds, steps, (.5, 2.), ('primary', 'tight')))
    table = {}
    with path.open(newline='') as stream:
        for r in csv.DictReader(stream):
            m, seed, step = int(r['m']), int(r['seed']), float(r['step'])
            tau, stop = float(r['tau']), r['stop']
            if subset and (m not in widths or r['target'] != '1+cos'):
                continue
            key = m, seed, step, tau, stop
            if int(r['n']) != 3 or r['target'] != '1+cos' or key not in expected or key in table:
                raise ValueError(f'{path}: unexpected or duplicate {key}')
            numeric = [float(value) for field, value in r.items() if field not in ('stop', 'target')]
            if not np.isfinite(numeric).all():
                raise ValueError(f'{path}: nonfinite {key}')
            residual_rms = np.linalg.norm([float(r[f'grid_error{j}']) for j in range(3)])/np.sqrt(3)
            limit = 1e-13 if stop == 'tight' else 1e-10
            if residual_rms > limit*(1+1e-9) or not np.isclose(float(r['rms']), residual_rms, rtol=1e-8, atol=1e-18):
                raise ValueError(f'{path}: invalid residual for {key}')
            reconstructed = (np.sqrt(m)*(9*(float(r['Y'])-float(r['Z']))-float(r['linear_control'])
                            -float(r['quadratic_control']))-float(r['flux'])+float(r['finite_center']))
            if not np.isclose(reconstructed, float(r['adjusted']), rtol=0, atol=1e-10):
                raise ValueError(f'{path}: inconsistent adjusted estimate for {key}')
            table[key] = float(r['adjusted']), float(r['time'])
    if table.keys() != expected:
        raise ValueError(f'{path}: missing {len(expected-table.keys())} planned records')
    for m, seed, step, tau in product(widths, seeds, steps, (.5, 2.)):
        if table[m, seed, step, tau, 'tight'][1] < table[m, seed, step, tau, 'primary'][1]:
            raise ValueError(f'{path}: tight stop precedes primary stop')
    return table


def contrast(table, seeds, step, stop):
    pairs = np.array([[table[m,s,step,2.,stop][0] - table[m,s,step,.5,stop][0]
                       for m in WIDTHS] for s in seeds])
    return pairs @ STENCIL.T


def intervals(values, label):
    n = len(values)
    mean = values.mean()
    se = values.std(ddof=1)/np.sqrt(n)
    radius = t.ppf(.975, n-1)*se
    family_radius = t.ppf(1-.05/(2*3), n-1)*se
    return {label: mean, label+'_se': se, label+'_lo': mean-radius, label+'_hi': mean+radius,
            label+'_family_lo': mean-family_radius, label+'_family_hi': mean+family_radius}


def joint_result(local_coefficients):
    n, k = local_coefficients.shape
    center = local_coefficients.mean(axis=0)
    precision = np.linalg.inv(np.cov(local_coefficients.T)/n)
    statistic = center @ precision @ center
    f_value = statistic*(n-k)/(k*(n-1))
    # Resample complete centered seed vectors under the joint zero null.
    # This preserves correlations and uses the same covariance for all draws.
    residuals = local_coefficients-center
    rng = np.random.default_rng(190736)
    exceed = 0
    total = 19999
    for offset in range(0,total,256):
        count = min(total-offset,256)
        ids = rng.integers(n,size=(count,n))
        means = residuals[ids].mean(axis=1)
        statistics = np.einsum('bi,ij,bj->b',means,precision,means)
        exceed += np.count_nonzero(statistics >= statistic)
    avg = intervals(local_coefficients.mean(axis=1),'equal_L')
    return dict(seeds=n, triples=k, T2=statistic, F=f_value, df1=k, df2=n-k,
                hotelling_p=f.sf(f_value,k,n-k), bootstrap_draws=total,
                bootstrap_p=(1+exceed)/(1+total),
                **{key:value for key,value in avg.items() if 'family' not in key})


def main(folder):
    seeds = range(1000,1256)
    steps = (1/64,1/128,1/256)
    control_seeds = range(24,36)
    full = checked(folder/'n3-curvature-independent.csv', WIDTHS, seeds, [1/128])
    ladder = checked(folder/'n3_step_ladder.csv', WIDTHS[1:], control_seeds, steps, subset=True)
    ladder.update(checked(folder/'n3-curvature-step-extension.csv', WIDTHS[:1], control_seeds, steps))
    tight = contrast(full, seeds, 1/128, 'tight')
    primary = contrast(full, seeds, 1/128, 'primary')
    coarse, middle, fine = (contrast(ladder,control_seeds,step,'tight') for step in steps)
    summaries = []
    for name, sample in [('primary_estimator', tight), ('tight_minus_primary_stop', tight-primary),
                         ('h128_minus_h64', middle-coarse), ('h256_minus_h128', fine-middle)]:
        for i in range(3):
            D = sample[:,i]
            summaries.append(dict(source=name, start_m=WIDTHS[i], mid_m=WIDTHS[i+1], end_m=WIDTHS[i+2],
                                  seeds=len(sample), **intervals(D,'D'), **intervals(LOG_SCALE[i]*D,'L'),
                                  max_abs_seed_D=np.max(np.abs(D))))
    save(folder/'n3-curvature-summary.csv',summaries)
    values = tight*LOG_SCALE
    comparisons = []
    for i,j in combinations(range(3),2):
        comparisons.append(dict(start_m_first=WIDTHS[i], start_m_second=WIDTHS[j], seeds=len(seeds),
                                correlation=np.corrcoef(values[:,i],values[:,j])[0,1],
                                **intervals(values[:,j]-values[:,i],'L_difference')))
    save(folder/'n3-curvature-comparisons.csv',comparisons)
    save(folder/'n3-curvature-joint.csv',[joint_result(values)])


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--folder',type=Path,default=Path('results-next'))
    main(p.parse_args().folder)
