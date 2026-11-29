"""Seed-cluster inference for the signed 1A population regression shortfall."""
import argparse
import csv
import sys
from pathlib import Path

import numpy as np

from sweep import COUNTS, WIDTHS, ROOT

sys.path.insert(0, str(ROOT))
from predecessor_path import predecessor_checkout

def load(path):
    with path.open() as f:
        return {(int(r['n']),int(r['m']),int(r['seed'])):r for r in csv.DictReader(f)}

def save(path,rows):
    with path.open('w',newline='') as f:
        out=csv.DictWriter(f,rows[0])
        out.writeheader()
        out.writerows(rows)

def fit_signed(m,scaled,bootstrap):
    # GLS fit of m*S to a signed amplitude times (m/m0)^(1-alpha).
    # This also works when the estimated shortfall changes sign.
    precision=np.linalg.inv(np.cov(bootstrap.T))
    alpha=np.linspace(-1,3,1601)
    basis=(m/m[0])**(1-alpha[:,None])
    weighted=basis@precision
    den=np.sum(weighted*basis,axis=1)
    data=np.vstack((scaled,bootstrap))
    score=(weighted@data.T)**2/den[:,None]
    best=score.argmax(axis=0)
    estimate=alpha[best]
    uncertainty=np.quantile(estimate[1:],[.025,.975])
    return dict(alpha=estimate[0],alpha_low=uncertainty[0],alpha_high=uncertainty[1],
                boundary_mass=np.mean((best[1:]==0)|(best[1:]==len(alpha)-1)),
                signed_amplitude_at_m0=(weighted[best[0]]@scaled)/den[best[0]]/m[0])

def summarize():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--release',type=Path,help='Predecessor release/layer-rate-bias checkout')
    a=p.parse_args()
    a.release = predecessor_checkout(a.release)
    raw=load(ROOT/'results/frozen.csv')
    static=load(ROOT/'results/1c/static.csv')
    relu=load(a.release/'layer-rates/width-runs.csv')
    refinement=load(ROOT/'results/frozen-refinement.csv')
    table,trend=[],[]
    for observable in ("D", "D_live"):
        for n, count in COUNTS.items():
            indices=np.random.default_rng(723492).integers(count,size=(4096,count))
            series = {key: [] for key in ('total', 'dynamic', 'absolute_dynamic')}
            bootstrap = {key: [] for key in series}
            for m in WIDTHS:
                keys=[(n,m,j) for j in range(count)]
                def col(dataset,key):
                    return np.asarray([float(dataset[k][key]) for k in keys])
                x=col(raw,'X')
                np.testing.assert_allclose(x,col(static,'X'),atol=1e-11)
                np.testing.assert_allclose(x,col(relu,'X'),atol=1e-11)
                raw_score=x*(col(raw,'c')*x-col(raw,observable))
                dynamic=x*(col(static,'D')-col(raw,observable))
                ex2=col(static,'EX2')
                cv=(col(static,'controlled_score')+dynamic)/ex2
                gap=x*(col(raw,observable)-col(relu,'D'))
                avg=np.mean(cv)
                boot=cv[indices].mean(axis=1)
                denominator=(x*x)[indices].mean(axis=1)
                def interval(samples):
                    return np.quantile(samples,[.025,.975])
                low,high=interval(boot)
                rlo,rhi=interval(raw_score[indices].mean(axis=1)/denominator)
                glo,ghi=interval(gap[indices].mean(axis=1)/denominator)
                ref=np.asarray([float(refinement[k][observable])-float(raw[k][observable]) for k in keys if k in refinement])
                table.append(dict(observable=observable,n=n,m=m,seeds=count,raw_shortfall=raw_score.mean()/(x@x/count),raw_lo=rlo,raw_hi=rhi,
                                controlled_shortfall=avg,controlled_lo=low,controlled_hi=high,
                                m_controlled=m*avg,m_lo=m*low,m_hi=m*high,
                                dynamic_shortfall=np.mean(dynamic/ex2),
                                relu_minus_frozen_shortfall=gap.mean()/(x@x/count),gap_lo=glo,gap_hi=ghi,
                                max_refined_D_difference=np.max(abs(ref)),refined_seeds=len(ref)))
                components = dict(total=cv, dynamic=dynamic/ex2, absolute_dynamic=np.abs(dynamic)/ex2)
                for kind, data in components.items():
                    series[kind].append(m*data.mean())
                    draws = data[indices].mean(axis=1)
                    bootstrap[kind].append(m*draws)
                    if kind != 'total':
                        table[-1][kind + '_m_mean'] = m*data.mean()
                        table[-1][kind + '_m_lo'], table[-1][kind + '_m_hi'] = interval(m*draws)
            for kind in series:
                fit = fit_signed(np.asarray(WIDTHS), np.asarray(series[kind]), np.stack(bootstrap[kind], axis=1))
                trend.append(dict(observable=observable, n=n, component=kind, **fit))
    save(ROOT/'results/frozen-summary.csv',table)
    save(ROOT/'results/frozen-trends.csv',trend)

if __name__=='__main__':
    summarize()
