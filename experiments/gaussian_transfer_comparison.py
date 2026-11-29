"""Paired Gaussian-minus-mirrored Softplus(2) comparison across common seed prefixes."""
import argparse
import csv
from pathlib import Path
import numpy as np

from gaussian_transfer import B, M, R, bounds, bootstrap_weights, checked, matrix, read
from static_ntk import COUNTS, write_rows


def compare(root,reversed_readouts):
    a=read([root/'gaussian-static.csv'])
    ma=read([root/'1c/static_mirror_smooth.csv'])
    f=read([root/f'activation-flow-smooth{x}.csv' for x in ('-pilot','','-extension')])
    mf=read([root/'activation-flow-mirrored.csv',root/'activation-flow-mirrored-holdout.csv'])
    rev=read([root/'activation-flow-softplus2-readout-reversed.csv']) if reversed_readouts else None
    with (root/'static-mirror-smooth-prefactors.csv').open() as stream:
        prefs={int(r['n']):float(r['paired_shortfall']) for r in csv.DictReader(stream)
               if r['activation']=='softplus' and float(r['param'])==2}
    for n,gn in COUNTS.items():
        mn=96 if n==5 else 8
        assert all(checked(group[n],count) for group,count in ((a,1024),(ma,96),(f,gn),(mf,mn)))
        if rev: assert checked(rev[n],gn)
        gstat=matrix(a[n],1024,'exact_controlled')
        mstat=matrix(ma[n],96,'controlled_shortfall')-matrix(ma[n],96,'diagonal_score')+prefs[n]/M
        ex2=float(a[n][0,M[0]]['EX2'])
        def gdyn(data):
            return matrix(data[n],gn,'X')*(matrix(data[n],gn,'D_static')-matrix(data[n],gn,'D'))/ex2
        dyn=gdyn(f)
        if rev:
            dyn=(dyn+gdyn(rev))/2
        mdyn=-matrix(mf[n],mn,'motion')
        terms=[gstat/1024,dyn/gn,-mstat/96,-mdyn/mn]
        difference=sum(g.sum(axis=0) for g in terms)
        draws=np.zeros((B,len(M)))
        # Each stratum contains independent seed families observed in exactly
        # the same subset of the four static/trained samples.
        cut=sorted({0,1024,gn,96,mn})
        for l,h in zip(cut[:-1],cut[1:]):
            data=sum(g[l:h] for g in terms if len(g)>=h)
            # Seed the draw by stratum as well as its size.
            w=np.random.default_rng(55192+l).multinomial(h-l,np.full(h-l,1/(h-l)),size=B)
            draws+=w@data
        lo,hi=bounds(draws)
        for j,m in enumerate(M):
            yield dict(n=n,m=m,iid_seeds=gn,mirror_seeds=mn,iid_anchor=1024,mirror_anchor=96,
                       mode='antithetic' if rev else 'iid',gaussian_S=(gstat.mean(axis=0)+dyn.mean(axis=0))[j],
                       mirrored_S=(mstat.mean(axis=0)+mdyn.mean(axis=0))[j],S_difference=difference[j],
                       lo=lo[j],hi=hi[j],root_difference=R[j]*difference[j],root_lo=R[j]*lo[j],root_hi=R[j]*hi[j])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--directory',type=Path,default=Path('results'))
    p.add_argument('--reversed',action='store_true')
    a=p.parse_args()
    tag='-paired' if a.reversed else ''
    write_rows(a.directory/f'gaussian{tag}-mirror-contrast.csv',compare(a.directory,a.reversed))
