"""Gaussian Softplus(2) signed-slope transfer: seed clusters, direct contrasts, root-term fits."""
import argparse
import csv
from functools import lru_cache
from pathlib import Path

import numpy as np

from activation_inference import fit as fit_exponent
from static_ntk import COUNTS, WIDTHS, write_rows

M=np.array(WIDTHS)
R=np.sqrt(M)
B=4096


def read(paths):
    out={n:{} for n in COUNTS}
    for path in paths:
        with path.open() as f:
            for row in csv.DictReader(f):
                if row['activation']!='softplus' or float(row['param'])!=2:
                    continue
                n=int(row['n'])
                k=int(row['seed']),int(row['m'])
                if k in out[n]:
                    raise ValueError(f'duplicate {n,k}')
                out[n][k]=row
    return out


@lru_cache(None)
def bootstrap_weights(n):
    return np.random.default_rng(852392+n).multinomial(n,np.full(n,1/n),size=B)/n


def models(root, draws, first):
    """GLS on sqrt(m)S. All parameters are signed; the endpoint is H(infinity)."""
    widths=M[first:]
    y=root[first:]
    bs=draws[:,first:]
    precision=np.linalg.inv(np.cov(bs.T))
    one=np.ones(len(widths))
    h=np.sqrt(widths[0]/widths)
    shape = {'constant':[one], 'inverse':[h], 'intercept_inverse':[one,h],
             'intercept_quarter':[one,np.sqrt(h)], 'intercept_log_inverse':[one,h,h*np.log(widths/widths[0])],
             'log_inverse':[h,h*np.log(widths/widths[0])]}
    for name,cols in shape.items():
        design=np.stack(cols,axis=1)
        transform=np.linalg.solve(design.T@precision@design,design.T@precision)
        coef=transform @ y
        err=y-design@coef
        obs=err @ precision @ err
        noise=bs-y
        centered=noise-(noise@transform.T) @ design.T
        nullstats=np.einsum('bi,bi->b',centered@precision,centered)
        p=(1+np.count_nonzero(nullstats>=obs))/(B+1)
        if name in ('inverse','log_inverse'):
            intercept=lo=hi=0.
        else:
            intercept=coef[0]
            lo,hi=np.quantile(bs@transform[0],[.025,.975])
        yield dict(model=name,min_width=widths[0],root_limit=intercept,
                   root_limit_lo=lo,root_limit_hi=hi,bootstrap_lack_p=p,lack_stat=obs)


def matrix(table,nseeds,field):
    return np.array([[float(table[s,m][field]) for m in WIDTHS] for s in range(nseeds)])


def checked(table,nseeds):
    return table.keys()=={(s,m) for s in range(nseeds) for m in WIDTHS}


def bounds(q): return tuple(np.quantile(q,[.025,.975],axis=0))


def analyze(stat,fwd,rev,nstatic):
    points, contrasts, fitted, exponents=[],[],[],[]
    for n,count in COUNTS.items():
        if not checked(stat[n],nstatic) or not checked(fwd[n],count) or (rev and not checked(rev[n],count)):
            raise ValueError(f'incomplete seed/width grid at N={n}')
        s=matrix(stat[n],nstatic,'exact_controlled')
        ex2=float(stat[n][0,M[0]]['EX2'])
        x=matrix(fwd[n],count,'X')
        st=matrix(fwd[n],count,'D_static')
        np.testing.assert_allclose(st,matrix(stat[n],count,'D_static'),rtol=0,atol=1e-10)
        np.testing.assert_allclose(x,matrix(stat[n],count,'X'),rtol=0,atol=1e-11)
        fd=matrix(fwd[n],count,'D')
        motion=fd-st
        # X=1-fbar0, so E[-X*motion]/EX2 has a target and f0-coupling part.
        unweighted=-motion/ex2
        coupling=(1-x)*motion/ex2
        samples=[('iid',unweighted,coupling,fd,x*fd,x*x)]
        if rev:
            xr=matrix(rev[n],count,'X')
            np.testing.assert_allclose(x+xr,2,rtol=0,atol=1e-11)
            np.testing.assert_allclose(matrix(fwd[n],count,'q0')+matrix(rev[n],count,'q0'),0,rtol=0,atol=1e-11)
            rd=matrix(rev[n],count,'D')
            rm=rd-matrix(rev[n],count,'D_static')
            samples.append(('antithetic',(unweighted-rm/ex2)/2,
                            (coupling+(1-xr)*rm/ex2)/2,(fd+rd)/2,(x*fd+xr*rd)/2,(x*x+xr*xr)/2))
        wf=bootstrap_weights(count)
        ws=bootstrap_weights(nstatic-count)
        sb=(count*(wf@s[:count])+(nstatic-count)*(ws@s[count:]))/nstatic
        c=float(stat[n][0,M[0]]['c'])
        for mode,target,corr,d,xd,x2 in samples:
            dynamic=target+corr
            total=dynamic.mean(axis=0)+s.mean(axis=0)
            root=R*total
            draw=sb+wf@dynamic
            rd=draw*R
            lo,hi=bounds(rd)
            # Triangle inequality for the deterministic total using matched dynamics.
            abs_dyn_boot=wf @ abs(dynamic)
            stat_lo,stat_hi=np.quantile(sb,[.0125,.9875],axis=0)
            envelope=R*(abs(s.mean(axis=0))+abs(dynamic).mean(axis=0))
            envelope_draws=R*(abs(sb)+abs_dyn_boot)
            envelope_hi=R*(np.maximum(abs(stat_lo),abs(stat_hi))+np.quantile(abs_dyn_boot,.975,axis=0))
            slo,shi=bounds(draw)
            dsd=dynamic.std(axis=0,ddof=1)
            base=dict(n=n,method=mode,flow_seeds=count,static_seeds=nstatic)
            raw=c-xd.mean(axis=0)/x2.mean(axis=0)
            per_component={}
            for label,value,rep in [('static',s.mean(axis=0),sb),('dynamic',dynamic.mean(axis=0),wf@dynamic),
                                    ('weighted_target',target.mean(axis=0),wf@target),
                                    ('initial_output_coupling',corr.mean(axis=0),wf@corr)]:
                left,right=bounds(rep)
                per_component[label]=value,left,right
            for j,m in enumerate(M):
                row=dict(**base,m=m,raw_shortfall=raw[j],S=total[j],S_lo=slo[j],S_hi=shi[j],
                         root_S=root[j],root_lo=lo[j],root_hi=hi[j],m_S=m*total[j],dynamic_seed_sd=dsd[j],
                         root_envelope=envelope[j],root_envelope_upper=envelope_hi[j])
                for key,(val,left,right) in per_component.items():
                    row[key]=val[j];row[key+'_lo']=left[j];row[key+'_hi']=right[j]
                points.append(row)
            # Adjacent root-width changes and longer predeclared windows.
            for i,j in [(k,k+1) for k in range(5)]+[(0,5),(2,5)]:
                dl,dh=bounds(rd[:,j]-rd[:,i])
                ratio=envelope_draws[:,j]/envelope_draws[:,i]
                rl,rh=bounds(ratio)
                contrasts.append(dict(**base,min_width=M[i],max_width=M[j],
                                      root_difference=root[j]-root[i],lo=dl,hi=dh,
                                      envelope_ratio=envelope[j]/envelope[i],ratio_lo=rl,ratio_hi=rh))
            for i in (0,2):
                fitted.extend(dict(**base,**r) for r in models(root,rd,i))
                exponents.append(dict(**base,min_width=M[i],**fit_exponent(total,draw,i)))
    return points,contrasts,fitted,exponents


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--directory',type=Path,default=Path('results'))
    p.add_argument('--static-seeds',type=int,default=1024)
    p.add_argument('--reversed',action='store_true')
    a=p.parse_args(); root=a.directory
    s=read([root/'gaussian-static.csv'])
    f=read([root/f'activation-flow-smooth{name}.csv' for name in ('-pilot','','-extension')])
    rev=read([root/'activation-flow-softplus2-readout-reversed.csv']) if a.reversed else None
    for name,rows in zip(('cells','contrasts','models','exponents'),analyze(s,f,rev,a.static_seeds)):
        stem='gaussian-paired' if rev else 'gaussian'
        write_rows(root/f'{stem}-{name}.csv',rows)


if __name__=='__main__':
    main()
