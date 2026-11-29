"""Joint width and leak-parameter bootstrap for the 1B Gaussian runs."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path

from predecessor_path import predecessor_checkout

import numpy as np
from leaky import COUNTS, GAMMAS, WIDTHS


def records(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))


def save(path, rows):
    with path.open('w', newline='') as out:
        writer = csv.DictWriter(out, fieldnames=rows[0]); writer.writeheader(); writer.writerows(rows)


def ci(x):
    return np.quantile(x, [.025, .975])


def summarize(path, predecessor, directory, prefix='leaky', counts=COUNTS):
    runs = defaultdict(dict)
    for row in records(path):
        n, m, gamma, seed = int(row['n']), int(row['m']), float(row['param']), int(row['seed'])
        group = runs[n, gamma, m]
        if seed in group:
            raise ValueError(f'duplicate {(n, gamma, m, seed)}')
        group[seed] = row
    reference = defaultdict(dict)
    for row in records(predecessor):
        reference[int(row['n']), int(row['m'])][int(row['seed'])] = row
    cells, trends, proportionality = [], [], []
    logw = np.log(WIDTHS)
    centered = logw - logw.mean()
    for n, count in counts.items():
        resample = np.random.default_rng(723492).integers(count, size=(4096, count))
        for gamma in GAMMAS:
            series = []
            replica = []
            for m in WIDTHS:
                group = runs[n, gamma, m]
                if sorted(group) != list(range(count)):
                    raise ValueError(f'incomplete N={n}, gamma={gamma}, width={m}')
                def field(key):
                    return np.array([float(group[j][key]) for j in range(count)])
                d, x, control = field('D'), field('X'), field('control')
                c = float(group[0]['c'])
                def slope(num, den):
                    return num.sum()/den.sum(), num[resample].sum(axis=1)/den[resample].sum(axis=1)
                rawscore = x*(c*x-d)
                raw, rawboot = slope(rawscore, x*x)
                mean, boot = slope(rawscore+control, x*x)
                blo, bhi = ci(boot)
                rlo, rhi = ci(rawboot)
                cells.append(dict(n=n, gamma=gamma, m=m, seeds=count, raw_shortfall=raw, raw_low=rlo, raw_high=rhi,
                                  controlled_shortfall=mean, controlled_low=blo, controlled_high=bhi,
                                  sqrt_m_shortfall=np.sqrt(m)*mean, amplitude_over_one_minus_gamma=np.sqrt(m)*mean/(1-gamma)))
                series.append(mean); replica.append(boot)
                if m == WIDTHS[-1]:
                    # Test S_gamma=(1-gamma) S_0 on a common seed draw; same raw estimator on both sides.
                    rows = reference[n, m]
                    x0 = np.array([float(rows[j]['X']) for j in range(count)])
                    d0 = np.array([float(rows[j]['D']) for j in range(count)])
                    zero, bzero = slope(x0*(c*x0-d0), x0*x0)
                    diff = np.sqrt(m)*(raw-(1-gamma)*zero)
                    dlo, dhi = ci(np.sqrt(m)*(rawboot-(1-gamma)*bzero))
                    proportionality.append(dict(n=n, gamma=gamma, m=m, seeds=count, sqrt_m_difference=diff, low=dlo, high=dhi))
            s = np.array(series)
            b = np.array(replica).T
            valid = (b>0).all(axis=1)
            if (s<=0).any() or not valid.all():
                raise ValueError(f'signed shortfalls do not support the log fit at N={n}, gamma={gamma}')
            alpha = -np.log(s) @ centered/(centered@centered)
            alo, ahi = ci(-np.log(b) @ centered/(centered@centered))
            last = np.log(s[-2]/s[-1])/np.log(4)
            llo, lhi = ci(np.log(b[:, -2]/b[:, -1])/np.log(4))
            trends.append(dict(n=n, gamma=gamma, seeds=count, alpha=alpha, low=alo, high=ahi, final_interval_alpha=last,
                               final_interval_low=llo, final_interval_high=lhi))
    for name, entries in [('cells',cells), ('trends',trends), ('amplitude',proportionality)]:
        save(directory/f'{prefix}-{name}.csv', entries)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input',type=Path,default=Path('results/leaky.csv'))
    parser.add_argument('--predecessor-runs',type=Path)
    parser.add_argument('--output-dir',type=Path,default=Path('results'))
    args = parser.parse_args()
    if args.predecessor_runs is None:
        args.predecessor_runs = predecessor_checkout() / 'layer-rates/width-runs.csv'
    summarize(args.input, args.predecessor_runs, args.output_dir)
