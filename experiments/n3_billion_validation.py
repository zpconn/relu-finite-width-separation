"""Independent finite-network calibration at 2^31 total mirrored neurons."""
import argparse
from pathlib import Path

import numpy as np
from scipy.stats import t

from n3_validation import data
from n3_width_models import paired_table, save


def observed(path, powers, seeds, step):
    widths, actual, values = paired_table(path, step, '1+cos', 'full')
    if list(widths) != [2**p for p in powers] or actual != list(seeds):
        raise ValueError(f'Incomplete planned width and seed combinations in {path}')
    return widths, values


def interval(components):
    """Welch interval for a sum of means of independent stratum contributions."""
    variances = np.array([part.var(ddof=1) / len(part) for part in components])
    total = variances.sum()
    df = total**2 / sum(v**2/(len(part)-1) for v, part in zip(variances, components))
    estimate = sum(part.mean() for part in components)
    half = t.ppf(.975, df) * np.sqrt(total)
    return dict(estimate=estimate, se=np.sqrt(total), df=df, lo=estimate-half, hi=estimate+half)


def log_coefficient(folder):
    return next(float(r['total']) for r in data(folder/'n3-radial-log.csv')
                if r['target']=='1+cos' and r['rate']=='paired')


def forecasts(folder):
    ws, coarse = observed(folder/'n3-width-537m.csv', (25,27,29), range(132,196), 1/256)
    # Three-width forecast recurrence at fourfold spaced widths. Its roots are
    # 1,1/2,1/2 for the logarithm or 1,1/2,1/4 for the quadratic.
    log_ref = log_coefficient(folder)
    basis = np.log(np.sqrt(ws))/np.sqrt(ws)
    target = 4*ws[-1]
    new_basis = np.log(np.sqrt(target))/np.sqrt(target)
    rows, series = [], {}
    forecasts = {
        'two_widths': ([0,-.5,1.5],0.),
        'two_widths_annular': ([0,-.5,1.5],log_ref*(new_basis - (-.5*basis[1]+1.5*basis[2]))),
        'three_widths_log_linear': ([.25,-1.25,2],0.),
        'three_widths_quadratic': ([.125,-.875,1.75],0.),
    }
    for name, (weights, offset) in forecasts.items():
        estimate = coarse @ weights + offset
        series[name] = estimate
        rows.append(dict(model=name,m=target,physical_step=1/256,seeds=len(coarse),**interval([estimate])))
    return rows, series


def validate(folder, predicted):
    ws, base = observed(folder/'n3-width-2b.csv',(27,29,31),range(196,260),1/256)
    _, fine = observed(folder/'n3-width-2b-h512.csv',(27,29,31),range(196,204),1/512)
    _, finest = observed(folder/'n3-width-2b-h1024.csv',(27,29,31),range(196,200),1/1024)
    basis = np.log(np.sqrt(ws))/np.sqrt(ws)
    log_ref = log_coefficient(folder)
    metrics = {f'direct_{m}': (np.eye(3)[i],0.) for i,m in enumerate(ws)}
    metrics.update(two_widths=([0,-1,2],0.),
                   two_widths_annular=([0,-1,2],-log_ref*(2*basis[-1]-basis[-2])),
                   three_widths_log_linear=([1,-4,4],0.),
                   three_widths_quadratic=([1/3,-2,8/3],0.))
    results = []
    for name,(weights,offset) in metrics.items():
        coarse = base @ weights + offset
        delta_1 = (fine-base[:8]) @ weights
        delta_2 = (finest-fine[:4]) @ weights
        # Each component is one independent stratum. The nested refinement
        # seeds retain the covariance between their main and correction terms.
        estimates = {
            'h256': [coarse],
            'h512_minus_h256': [delta_1],
            'h1024_minus_h512': [delta_2],
            'linearity_residual': [2*delta_2-delta_1[:4]],
            'h0_from_h512': [coarse[:8]/8 + 2*delta_1, 7*coarse[8:]/8],
            'h0_from_h1024': [coarse[:4]/16 + delta_1[:4]/2 + 2*delta_2,
                                coarse[4:8]/16 + delta_1[4:]/2, 7*coarse[8:]/8],
        }
        for scheme,parts in estimates.items():
            results.append(dict(model=name,scheme=scheme,**interval(parts)))
    save(folder/'n3-2b-calibration.csv',results)
    comparisons = [dict(model=name, observed=base[:,-1].mean(), forecast=series.mean(),
                        **interval([base[:,-1],-series])) for name,series in predicted.items()]
    save(folder/'n3-2b-forecast-validation.csv',comparisons)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--folder',type=Path,default=Path('results-next'))
    parser.add_argument('--stage',choices=['forecast','validate'],required=True)
    args=parser.parse_args()
    rows, predicted=forecasts(args.folder)
    if args.stage=='forecast':
        save(args.folder/'n3-2b-forecasts.csv',rows)
    else:
        validate(args.folder,predicted)
