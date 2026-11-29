"""Held-out replication and additive radial localization of the live readout."""
import numpy as np
from sweep import ROOT, WIDTHS
from extra import COUNTS
from models import boot_means, model_fit
from analyze import load, save

EDGES = np.r_[0., 2.**np.arange(-8,1), np.inf]

def main():
    raw=load(ROOT/'results/frozen-extra.csv')
    summary, models, localization, shell_means, contrasts=[], [], [], [], []
    for n, count in COUNTS.items():
        # Reproducibility guard against fitting to a partially written stream.
        seeds=sorted({k[2] for k in raw if k[0]==n})
        assert len(seeds)==count
        obs=np.empty((count,len(WIDTHS),2))
        absolute_dynamic=np.empty((count,len(WIDTHS)))
        shells=np.empty((count,len(WIDTHS),10))
        for j,m in enumerate(WIDTHS):
            for k,seed in enumerate(seeds):
                v=raw[n,m,seed]
                for t,label in enumerate(['frozen','live']):
                    d=n*n*(float(v[label+'_slow'])-float(v[label+'_fast']))
                    dynamic=float(v['X'])*(float(v['D'])-d)
                    if t==0:
                        absolute_dynamic[k,j]=m*abs(dynamic)/float(v['EX2'])
                    score=dynamic+float(v['quadratic_adjusted'])
                    obs[k,j,t]=m*score/float(v['EX2'])
                for b in range(10):
                    shells[k,j,b]=-m*float(v['X'])*float(v[f'shell_{b}'])/float(v['EX2'])
        np.testing.assert_allclose(shells.sum(axis=2),obs[:,:,1]-obs[:,:,0],rtol=2e-7,atol=1e-5)
        for data,label in [(obs[:,:,0], 'D'), (obs[:,:,1], 'D_live'), (absolute_dynamic, 'absolute_dynamic')]:
            means=data.mean(axis=0)
            draws=boot_means(data)
            for j,m in enumerate(WIDTHS):
                lo,hi=np.quantile(draws[:,j],[.025,.975])
                summary.append(dict(n=n,m=m,readout=label,seeds=count,m_shortfall=means[j],m_lo=lo,m_hi=hi))
            for r in model_fit(means,draws):
                models.append(dict(n=n,readout=label,**r))
        # In scaled live-minus-frozen shortfall the deterministic fit weights sum
        # linearly over shells, so contributions recover the aggregate log slope.
        delta = shells.sum(axis=2)
        covariance=np.cov(boot_means(delta).T)
        precision=np.linalg.inv(covariance)
        design=np.column_stack((np.ones(len(WIDTHS)),np.log(np.asarray(WIDTHS)/WIDTHS[0])))
        slope_weights=np.linalg.solve(design.T@precision@design,design.T@precision)[1]
        shell_slopes=np.einsum('i,kib->kb',slope_weights,shells)
        slope_draws=boot_means(shell_slopes)
        for b in range(10):
            lo,hi=np.quantile(slope_draws[:,b],[.025,.975])
            localization.append(dict(n=n,lower=EDGES[b],upper=EDGES[b+1],B=shell_slopes[:,b].mean(),B_lo=lo,B_hi=hi))
            cell_draws=boot_means(shells[:,:,b])
            for j,m in enumerate(WIDTHS):
                lo,hi=np.quantile(cell_draws[:,j],[.025,.975])
                shell_means.append(dict(n=n,m=m,lower=EDGES[b],upper=EDGES[b+1],m_delta=shells[:,j,b].mean(),lo=lo,hi=hi))
        for b in range(9):
            below=shell_slopes[:,:b+1].sum(axis=1).mean()
            total=shell_slopes.sum(axis=1).mean()
            frac_draws=slope_draws[:,:b+1].sum(axis=1)/slope_draws.sum(axis=1)
            lo,hi=np.quantile(frac_draws,[.025,.975])
            contrasts.append(dict(n=n,rmax=EDGES[b+1],B_total=total,B_below=below,share=below/total,share_lo=lo,share_hi=hi))
    for filename,data in [('frozen-extra-summary',summary),('frozen-extra-models',models),
                          ('frozen-radial-slopes',localization),('frozen-radial-means',shell_means),
                          ('frozen-radial-cumulative',contrasts)]:
        save(ROOT/'results'/(filename+'.csv'),data)

if __name__=='__main__':
    main()
