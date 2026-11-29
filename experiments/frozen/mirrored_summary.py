"""Matched endpoint and kernel-motion inference for the mirrored 1A ablation."""
import csv
from pathlib import Path

import numpy as np
from analyze import save
from models import boot_means
from sweep import ROOT, WIDTHS

def indexed(path, target=None):
    with path.open() as stream:
        out = {}
        for r in csv.DictReader(stream):
            n, tau = int(r['n']), float(r['tau'])
            if n not in (3,5,7) or tau not in (.5,2.):
                continue
            if target and r['target'] != target:
                continue
            k = n,int(r['m']),int(r['seed']),tau
            if k in out:
                raise ValueError(f'duplicate {k} in {path}')
            out[k]=r
        return out

def record(base, data, cells, trends):
    # Seed x width. For signed powers require coherent signs over the window.
    means=data.mean(axis=0)
    draws=boot_means(data)
    for j,m in enumerate(WIDTHS):
        lo,hi=np.quantile(draws[:,j],[.025,.975])
        cells.append(dict(**base,m=m,seeds=len(data),mean=means[j],lo=lo,hi=hi))
    for start in (0,3):
        x=np.log(WIDTHS[start:])
        y=means[start:]
        b=draws[:,start:]
        same_sign=(b>0).all(axis=1)|(b<0).all(axis=1)
        weights=(x-x.mean())/np.sum((x-x.mean())**2)
        alpha=lo=hi=''
        if np.all(y>0) or np.all(y<0):
            alpha=-np.dot(np.log(np.abs(y)),weights)
            if same_sign.mean()>=.975:
                lo,hi=np.quantile(-np.log(np.abs(b[same_sign]))@weights,[.025,.975])
        trends.append(dict(**base,m_min=WIDTHS[start],m_max=WIDTHS[-1],seeds=len(data),
                           alpha=alpha,alpha_lo=lo,alpha_hi=hi,sign_coherence=same_sign.mean()))

def main():
    raw=indexed(ROOT/'results/frozen-mirrored.csv')
    control=indexed(ROOT/'results/frozen-mirrored-control.csv')
    kink=indexed(ROOT/'results/1d/antisymmetric_runs.csv',target='1+cos')
    refine=indexed(ROOT/'results/frozen-mirrored-refinement.csv')
    cells,trends=[],[]
    for n in (3,5,7):
        # Axis order is seed, width, copy (slow/fast).
        def field(records,key,seeds):
            return np.array([[[float(records[n,m,s,t][key]) for t in (.5,2.)]
                              for m in WIDTHS] for s in range(seeds)])
        count=256
        matched=24
        z=field(raw,'Z_static',count)
        inf=field(raw,'Z_infinite',count)
        np.testing.assert_allclose(z[:matched],field(kink,'Z_static',matched),atol=1e-12,rtol=0)
        np.testing.assert_allclose(inf[:matched],field(kink,'Z_infinite',matched),atol=1e-12,rtol=0)
        q=field(control,'scaled_quadratic_adjusted',count)
        static_raw=n*n*(z-inf)
        np.testing.assert_allclose(static_raw,field(control,'scaled_raw',count),atol=1e-11,rtol=0)
        datasets=[('global_frozen',field(raw,'Y_fixed',count),count),
                  ('training_frozen_live_readout',field(raw,'Y_live',count),count),
                  ('relu',field(kink,'Y',matched),matched)]
        for label,y,size in datasets:
            dynamic=n*n*(y-z[:size])
            total=q[:size]+dynamic
            raw_total=static_raw[:size]+dynamic
            for metric,tensor in [('total_raw',raw_total),('total_adjusted',total),
                                  ('static_adjusted',q[:size]),('dynamic',dynamic)]:
                # For individual rates, metrics are N²(Y-Z). For paired contrast,
                # fast-minus-slow gives the signed contribution to the shortfall.
                comparisons=[('0.5',tensor[:,:,0]),('2',tensor[:,:,1]),
                             ('paired',tensor[:,:,1]-tensor[:,:,0])]
                for tau,values in comparisons:
                    keys=dict(n=n,flow=label,tau=tau,metric=metric)
                    record(keys,values,cells,trends)
                    if metric=='dynamic':
                        record(dict(keys,metric='absolute_dynamic'),np.abs(values),cells,trends)
            if label.startswith(('global','training')):
                gap=n*n*(field(kink,'Y',matched)-y[:matched])
                record(dict(n=n,flow=label,tau='paired',metric='matched_relu_excess'),
                       gap[:,:,1]-gap[:,:,0],cells,trends)
        for key in ('Y_fixed','Y_live'):
            sensitivity=n*n*(field(refine,key,8)-field(raw,key,8))
            print(n,key,'max paired change at largest width:',
                  abs(sensitivity[:,-1,1]-sensitivity[:,-1,0]).max())
    save(ROOT/'results/frozen-mirrored-summary.csv',cells)
    save(ROOT/'results/frozen-mirrored-trends.csv',trends)

if __name__=='__main__':
    main()
