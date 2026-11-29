"""Signed total shortfall, bootstrap model checks, and magnitude envelope for mirrored smooth flow."""
import argparse
import csv
from functools import lru_cache
from pathlib import Path

import numpy as np

from kernel_reference import ACTIVATIONS
from static_ntk import WIDTHS, write_rows

BOOT = 4096
M = np.asarray(WIDTHS)
ALPHAS = np.linspace(-1.,3.,1601)
DESIGN = [(a,p,n) for a,p in ACTIVATIONS if a not in ('relu','leakyrelu') for n in (3,5,7)]


def load(path):
    data = {k:{} for k in DESIGN}
    with path.open() as f:
        for r in csv.DictReader(f):
            k = r['activation'],float(r['param']),int(r['n'])
            ident = int(r['seed']),int(r['m'])
            if ident in data[k]:
                raise ValueError(f'duplicate {k,ident}')
            data[k][ident] = r
    return data


@lru_cache(None)
def indices(shared, nstatic):
    rng = np.random.default_rng(835721)
    return (rng.integers(shared,size=(BOOT,shared)),
            (rng.integers(shared,nstatic,size=(BOOT,nstatic-shared)) if shared<nstatic
             else np.empty((BOOT,0),dtype=int)))


def bootstrap(static, motion):
    # Keep all width and static/flow covariances from the overlapping clusters.
    sf,ss = indices(len(motion),len(static))
    sboot = (static[sf].sum(axis=1)+static[ss].sum(axis=1))/len(static)
    mboot = motion[sf].mean(axis=1)
    absboot = abs(motion[sf]).mean(axis=1)
    total = static.mean(axis=0) - motion.mean(axis=0)
    return (total, sboot-mboot, abs(static.mean(axis=0))+abs(motion).mean(axis=0),
            abs(sboot)+absboot)


def fit(x, y, draws, alpha_choices):
    # Eight matched seeds give an unstable inverse 6x6 covariance matrix.
    # Use fixed marginal precision in the objective; resampling respects correlation.
    inverse_var = 1/draws.var(axis=0,ddof=1)
    basis = np.exp((1-alpha_choices[:,None])*x)
    weighted = basis*inverse_var
    den = (weighted*basis).sum(axis=1)
    def estimates(arr):
        num=arr @ weighted.T
        j = np.argmax(num**2/den,axis=1)
        return j,num[np.arange(len(arr)),j]/den[j]
    j,a = estimates(y[None,:])
    fitted = a*basis[j[0]]
    stat = np.sum((y-fitted)**2*inverse_var)
    jboot,_=estimates(draws)
    null = draws - y + fitted
    jnull,anull = estimates(null)
    nullstat = np.sum((null-anull[:,None]*basis[jnull])**2*inverse_var,axis=1)
    lo,hi=np.quantile(alpha_choices[jboot],[.025,.975])
    return dict(alpha=alpha_choices[j[0]],alpha_lo=lo,alpha_hi=hi,amplitude=a[0],
                bootstrap_boundary_fraction=(np.mean((jboot==0)|(jboot==len(alpha_choices)-1))
                                             if len(alpha_choices)>1 else ''),
                lack_stat=stat,lack_p=(1+np.count_nonzero(nullstat>=stat))/(len(null)+1))


def records(srows, frows, nstatic, nmotion, prefactors=None, design=DESIGN):
    cells, trends = [], []
    for act,param,n in design:
        key=act,param,n
        stat,flow = srows[key],frows[key]
        skeys={(s,m) for s in range(nstatic) for m in WIDTHS}
        fkeys={(s,m) for s in range(nmotion) for m in WIDTHS}
        if set(stat)!=skeys or set(flow)!=fkeys:
            raise ValueError(f'incomplete or unexpected design {key} static={len(stat)}/{len(skeys)}, flow={len(flow)}/{len(fkeys)}')
        def matrix(table,field,count):
            return np.array([[float(table[s,m][field]) for m in WIDTHS] for s in range(count)])
        np.testing.assert_allclose(matrix(stat,'X',nstatic),1,atol=0,rtol=0)
        np.testing.assert_allclose(matrix(stat,'D_static',nmotion),matrix(flow,'D_static',nmotion),rtol=0,atol=1e-10)
        motion = matrix(flow,'motion',nmotion)
        projected = matrix(flow,'projected_motion',nmotion)
        score = matrix(stat,'controlled_shortfall',nstatic)
        if prefactors is not None:
            # The same-neuron diagonal is unbiased for the exact Taylor coefficient/m.
            score += prefactors[key]/M - matrix(stat,'diagonal_score',nstatic)
        y,draws,envelope,eboot=bootstrap(score,motion)
        lo,hi = np.quantile(draws,[.025,.975],axis=0)
        # Conservative pointwise bound on |E S| using simultaneous 97.5% upper
        # component bounds with a Bonferroni split (absolute static via 98.75% two tails).
        sf,ss=indices(nmotion,nstatic)
        sboot=(score[sf].sum(axis=1)+score[ss].sum(axis=1))/nstatic
        sl,sh=np.quantile(sboot,[.0125,.9875],axis=0)
        abs_upper=np.maximum(abs(sl),abs(sh))+np.quantile(abs(motion[sf]).mean(axis=1),.975,axis=0)
        ident=dict(activation=act,param=param,n=n,paired_seeds=nmotion,static_seeds=nstatic)
        for j,m in enumerate(WIDTHS):
            cells.append(dict(**ident,m=m,static_score=score[:,j].mean(),motion=motion[:,j].mean(),
                              raw_total=matrix(stat,'raw_score',nmotion)[:,j].mean()-motion[:,j].mean(),
                              signed_shortfall=y[j],lo=lo[j],hi=hi[j],m_signed=m*y[j],
                              envelope=envelope[j],envelope_upper=abs_upper[j],m_envelope=m*envelope[j],
                              max_projection_sensitivity=abs(motion[:,j]-projected[:,j]).max()))
        for start,design in [(0,'six_widths'),(2,'four_widest')]:
            widths=M[start:]
            x=np.log(widths/widths[0])
            for metric,data,sample in [('signed',y,draws),('envelope',envelope,eboot)]:
                scaled=widths*data[start:]
                boots=widths*sample[:,start:]
                for model,alphas in [('free',ALPHAS),('inverse',np.array([1.])),('half',np.array([.5]))]:
                    trends.append(dict(**ident,widths=design,metric=metric,model=model,
                                       **fit(x,scaled,boots,alphas)))
    return cells,trends


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--static',type=Path,default=Path('results/1c/static_mirror_smooth.csv'))
    p.add_argument('--flow',type=Path,default=Path('results/activation-flow-mirrored.csv'))
    p.add_argument('--prefix',type=Path,default=Path('results/static-mirror-smooth'))
    p.add_argument('--static-seeds',type=int,default=96)
    p.add_argument('--paired-seeds',type=int,default=8)
    p.add_argument('--prefactors',type=Path,help='Use exact integrated diagonal coefficients instead of their empirical estimates')
    a=p.parse_args()
    pref=None
    if a.prefactors:
        with a.prefactors.open() as f:
            pref={(r['activation'],float(r['param']),int(r['n'])):float(r['paired_shortfall']) for r in csv.DictReader(f)}
    cells,trends=records(load(a.static),load(a.flow),a.static_seeds,a.paired_seeds,pref)
    write_rows(Path(str(a.prefix)+'-cells.csv'),cells)
    write_rows(Path(str(a.prefix)+'-fits.csv'),trends)


if __name__=='__main__':
    main()
