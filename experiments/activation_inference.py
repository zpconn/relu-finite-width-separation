"""Combine same-network nonlinear increments with a centered static anchor.

Input files may have unequal numbers of seed families. Inference requires
complete width series; malformed families are reported rather than dropped.
"""
import argparse
import csv
from collections import defaultdict
import numpy as np
from scipy.stats import chi2

WIDTHS = np.array([512, 2048, 8192, 32768, 131072, 524288])


def load(paths):
    groups = defaultdict(lambda: defaultdict(dict))
    for path in paths:
        with open(path, newline='') as f:
            for r in csv.DictReader(f):
                key = r['activation'], float(r['param']), int(r['n'])
                seed, width = int(r['seed']), int(r['m'])
                bucket = groups[key][seed]
                if width in bucket:
                    raise ValueError(f'duplicate {key, seed, width}')
                bucket[width] = r
    return groups


def matrix(group, seeds, field):
    return np.array([[float(group[s][m][field]) for m in WIDTHS] for s in seeds])


def verify(group):
    for seed, rows in group.items():
        if set(rows) != set(WIDTHS):
            raise ValueError(f'incomplete width series, seed {seed}, widths {sorted(rows)}')


def fit(series, bootstrap, start):
    """Signed GLS profile over exponent and amplitude; include wide unidentified intervals."""
    widths = WIDTHS[start:]
    v = widths * series[start:]
    boot = bootstrap[:, start:] * widths
    prec = np.linalg.pinv(np.cov(boot, rowvar=False), rcond=1e-9)
    alphas = np.linspace(-1, 3, 801)
    shape = (widths/widths[0])[None,:] ** (1-alphas[:,None])
    weighted = shape @ prec
    norm = np.sqrt((weighted*shape).sum(axis=1))
    data = np.vstack([v, boot])
    scores = (data @ weighted.T / norm)**2
    best = scores.argmax(axis=1)
    a = alphas[best]
    chisq = max(0., v @ prec @ v - scores[0, best[0]])
    # Nested kinetic comparison S=A/m+B/sqrt(m), both signed.
    mixed = np.column_stack((np.ones(len(widths)),np.sqrt(widths)))
    coeff = np.linalg.solve(mixed.T @ prec @ mixed, mixed.T @ prec) @ data.T
    bounds = np.quantile(coeff[1,1:], [.025,.975])
    # Bootstrap lack-of-fit for a pure inverse-width law. Recentering enforces
    # the null while retaining the empirical width covariance.
    ones = np.ones(len(widths))
    project = np.eye(len(widths))-np.outer(ones,ones @ prec)/(ones @ prec @ ones)
    errors = data @ project.T
    q_null = errors[0] @ prec @ errors[0]
    noise = errors[1:]-errors[0]
    q_noise = np.einsum('ij,ij->i', noise @ prec, noise)
    null_p = (1+np.count_nonzero(q_noise>=q_null))/(1+len(q_noise))
    return dict(root_term=coeff[1,0],root_lo=bounds[0],root_hi=bounds[1],inverse_p=null_p,
                alpha=a[0], alpha_lo=np.quantile(a[1:], .025), alpha_hi=np.quantile(a[1:], .975),
                boundary_fraction=np.mean((best[1:] == 0)|(best[1:] == len(alphas)-1)),
                chisq=chisq, fit_p_approx=chi2.sf(chisq, len(v)-2))


def run(dynamics, anchors, second=None, endpoint="interpolation"):
    summaries, fits = [], []
    for key, nonlinear in sorted(dynamics.items()):
        anchor = (second or anchors)[key]
        verify(nonlinear)
        verify(anchor)
        ds, ss = sorted(nonlinear), sorted(anchor)
        both = set(ds)&set(ss)
        if both:
            for name in ('X','D_static'):
                if name not in next(iter(next(iter(anchor.values())).values())):
                    continue
                np.testing.assert_allclose(matrix(nonlinear, sorted(both), name),
                                           matrix(anchor, sorted(both), name), atol=2e-9, rtol=2e-9)
        entry = anchors[key][0][WIDTHS[0]]
        denom, c = float(entry['EX2']), float(entry['c'])
        x, d = matrix(nonlinear, ds, 'X'), matrix(nonlinear, ds, 'D')
        if endpoint == 'H':
            d = key[2]**2 * (matrix(nonlinear, ds, 'mean_H_slow')-matrix(nonlinear, ds, 'mean_H_fast'))
        delta = x*(matrix(nonlinear, ds,'D_static')-d)/denom
        stat = matrix(anchor, ss, 'controlled_shortfall' if second else 'static_score')
        est = delta.mean(axis=0)+stat.mean(axis=0)
        rng = np.random.default_rng(430910)
        draws = np.zeros((4096, len(WIDTHS)))
        absolute_draws = np.zeros_like(draws)
        # Stratify by which parts of the estimator each seed contributed to.
        for labels in (both, set(ds)-both, set(ss)-both):
            labels = sorted(labels)
            if not labels:
                continue
            values = np.zeros((len(labels), len(WIDTHS)))
            if labels[0] in ds:
                values += delta[[ds.index(s) for s in labels]]/len(ds)
            if labels[0] in ss:
                values += stat[[ss.index(s) for s in labels]]/len(ss)
            indices = rng.integers(len(values), size=(len(draws),len(values)))
            draws += values[indices].sum(axis=1)
            if labels[0] in ds:
                motion = np.abs(delta[[ds.index(s) for s in labels]])
                absolute_draws += motion[indices].sum(axis=1)/len(ds)
        lo, hi = np.quantile(draws, [.025,.975],axis=0)
        base = dict(activation=key[0], param=key[1], n=key[2], seeds=len(ds), static_seeds=len(ss), c=c)
        raw = c-(d*x).sum(axis=0)/(x*x).sum(axis=0)
        for j,m in enumerate(WIDTHS):
            summaries.append(dict(**base, m=m, raw=raw[j], shortfall=est[j], lo=lo[j], hi=hi[j],
                                  static=stat[:,j].mean(), dynamic=delta[:,j].mean(),
                                  abs_dynamic=np.abs(delta[:,j]).mean()))
        for start in (0,2):
            for metric,center,replicates in [('shortfall',est,draws),
                                             ('absolute_dynamic',np.abs(delta).mean(axis=0),absolute_draws)]:
                fits.append(dict(**base, metric=metric, min_width=WIDTHS[start], **fit(center,replicates,start)))
    return summaries,fits


def save(path, rows):
    with open(path,'w',newline='') as f:
        w = csv.DictWriter(f,fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('flow',nargs='+')
    p.add_argument('--anchor',default='results/activation-static-control.csv')
    p.add_argument('--second-order', help='sign-conditioned static anchors with normalized controlled_shortfall column')
    p.add_argument('--prefix',default='results/activation')
    p.add_argument('--endpoint', choices=('interpolation','H'),default='interpolation')
    opts=p.parse_args()
    sums,fits=run(load(opts.flow),load([opts.anchor]),load([opts.second_order]) if opts.second_order else None, opts.endpoint)
    save(opts.prefix+'-summary.csv',sums)
    save(opts.prefix+'-fits.csv',fits)
