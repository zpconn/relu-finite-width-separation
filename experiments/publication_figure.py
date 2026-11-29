"""Generate the experiment summary figure directly from the raw-study summaries."""
import csv
from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np


def read(path):
    with open(path, newline='') as f:
        return list(csv.DictReader(f))


def select(rows, **fields):
    return [r for r in rows if all(r[k] == str(v) for k, v in fields.items())]


def plot(path=Path('results')):
    fig, (a,b,d) = plt.subplots(1,3, figsize=(12,3.9), constrained_layout=True)
    colors = ['#265d91','#ba503e','#35745b']
    widths=np.array([512,2048,8192,32768,131072,524288])
    groups = read(path/'activation-summary.csv')
    for gamma,color in zip([0.1,0.25,0.5],colors):
        rows=sorted(select(groups,activation='leakyrelu',param=gamma,n=5),key=lambda r:int(r['m']))
        a.plot(np.log2(widths), [np.sqrt(int(r['m']))*float(r['shortfall']) for r in rows],
               marker='o',ms=4,color=color,label=f'γ = {gamma}')
        a.fill_between(np.log2(widths), *[np.sqrt(widths)*np.array([float(r[k]) for r in rows])
                                        for k in ('lo','hi')], color=color,alpha=.13)
    a.set(title='LeakyReLU • N = 5',xlabel='Network width m',ylabel='√m × signed shortfall')
    a.set_xticks([9,13,17,19],['512','8k','131k','524k'])
    a.legend(frameon=False)
    cells=read(path/'1d/antisymmetric_cells.csv')
    for target,fmt,color in [('1+cos','o',colors[0]),('constant','s',colors[1])]:
        rows=sorted(select(cells,m=524288,metric='controlled_shortfall',target=target),key=lambda r:int(r['n']))
        ns=np.array([int(r['n']) for r in rows])
        y,lo,hi=[np.sqrt(524288)*np.array([float(r[k]) for r in rows])/ns for k in ('mean','lo','hi')]
        b.errorbar(ns,y,yerr=[y-lo,hi-y],fmt=fmt+'-',capsize=2,color=color,ms=4,
                   label='1 + cos u' if target=='1+cos' else 'Constant')
    b.set(title='Mirrored ReLU • m = 524,288',xlabel='Grid size N',ylabel='√m × shortfall / N')
    b.set_xticks([3,5,7,9,11,15])
    b.legend(frameon=False)
    refs=read(path/'refinement-controlled.csv')
    for n,fmt,color in [(3,'o',colors[0]),(5,'s',colors[1])]:
        rows=select(refs,n=n,metric='alpha_final')
        rows=sorted([r for r in rows if 'minus' not in r['step']],key=lambda r:-float(r['step']))
        x=np.arange(len(rows))+(-.045 if n==3 else .045)
        y,lo,hi=[np.array([float(r[k]) for r in rows]) for k in ('estimate','low95','high95')]
        d.errorbar(x,y,[y-lo,hi-y],fmt=fmt+'-',capsize=2,ms=4,color=color,label=f'N = {n}')
    d.axhline(.5,c='0.4',ls=':',lw=1)
    d.set(title='ReLU • independent widths',xlabel='Heun step',ylabel='Final-interval exponent')
    d.set_xticks(range(4),['1/4','1/8','1/16','1/32'])
    d.legend(frameon=True,facecolor='white',framealpha=1,edgecolor='none',loc='lower center',ncol=2)
    for ax in (a,b,d):
        ax.spines[['top','right']].set_visible(False)
        ax.grid(axis='y',alpha=.18)
    fig.savefig(path/'phase-one.png',dpi=200)
    plt.close(fig)


def coefficient_figure(path=Path('results')):
    fig, (gaussian, mirrored) = plt.subplots(1, 2, figsize=(9.6, 3.7),
                                             constrained_layout=True)
    blue, rust = '#265d91', '#b64736'
    gaussian_rows = select(read(path / 'gaussian-kink-comparison.csv'),
                           m=524288, component='kappa')
    gaussian_rows.sort(key=lambda row: int(row['n']))
    ns = [int(row['n']) for row in gaussian_rows]
    observed, low, high, predicted = [
        np.array([float(row[key]) for row in gaussian_rows]) * 1000
        for key in ('empirical', 'low95', 'high95', 'model')]
    gaussian.errorbar(ns, observed, yerr=[observed-low, high-observed],
                      fmt='o', capsize=3, color=blue, label='Measured')
    gaussian.plot(ns, predicted, marker='x', ls='--', color=rust, label='Limit prediction')
    gaussian.set(title='Gaussian initialization • m = 524,288',
                 xlabel='Grid size N', ylabel='Paired shortfall × 1,000', xticks=ns)
    gaussian.legend(frameon=False)

    rows = select(read(path / 'boundary_transport_precision_summary.csv'),
                  target='1+cos', n=3, tau='paired', estimator='direct', step=0.015625)
    rows.sort(key=lambda row: int(row['m']))
    latest, = select(read(path / 'boundary_transport_holdout_analysis.csv'),
                     target='1+cos', tau='paired', test='holdout_direct')
    for col, points, positions, name in [
        (blue, rows, [int(row['m']) for row in rows], 'Calibration cohort'),
        (rust, [latest], [2**25], 'Held-out cohort'),
    ]:
        y, low, high = [np.array([float(row[key]) for row in points])
                        for key in ('observed', 'lo', 'hi')]
        mirrored.errorbar(np.log2(positions), y, yerr=[y-low, high-y], fmt='o',
                          lw=1.3, capsize=3, color=col, label=name)
    mirrored.axhline(float(latest['ref']), color='#393939', ls='--', label='Predicted limit')
    mirrored.set(title='Mirrored initialization • N = 3', xlabel='Network width m',
                 ylabel='√m × paired shortfall')
    mirrored.set_xticks([19, 21, 23, 25], ['524k', '2.10M', '8.39M', '33.55M'])
    mirrored.legend(frameon=False, fontsize=9, loc='lower right')
    for ax in (gaussian, mirrored):
        ax.spines[['top', 'right']].set_visible(False)
        ax.grid(axis='y', alpha=.18)
    fig.savefig(path / 'coefficient-check.png', dpi=200)
    plt.close(fig)


if __name__=='__main__':
    plot()
    coefficient_figure()
