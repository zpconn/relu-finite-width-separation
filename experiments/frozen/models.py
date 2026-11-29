"""Compare signed power and (A+B log m)/m fits by a bootstrap lack-of-fit test."""
import csv
from pathlib import Path

import numpy as np
from sweep import ROOT, WIDTHS, COUNTS
from analyze import load, save, fit_signed

M=np.asarray(WIDTHS)
BOOT=4096

def boot_means(data):
    # Input and output arrays have one row per seed or bootstrap replicate.
    idx = np.random.default_rng(723492).integers(len(data),size=(BOOT,len(data)))
    return np.column_stack([data[:,j][idx].mean(axis=1) for j in range(data.shape[1])])

def model_fit(means, draws):
    precision=np.linalg.inv(np.cov(draws.T))
    x=np.log(M/M[0])
    logarithmic=np.column_stack((np.ones_like(x),x))
    coeff=np.linalg.solve(logarithmic.T@precision@logarithmic,logarithmic.T@precision)
    mixed=np.column_stack((np.ones_like(x),np.sqrt(M)-np.sqrt(M[0])))
    mixed_coeff=np.linalg.solve(mixed.T@precision@mixed,mixed.T@precision)
    alphas=np.linspace(-1,3,1601)
    basis=np.exp((1-alphas[:,None])*x[None,:])
    weighted=basis@precision
    den=(weighted*basis).sum(axis=1)
    def power_fit(data):
        num=weighted@data.T
        idx=(num**2/den[:,None]).argmax(axis=0)
        amp=num[idx,np.arange(len(data))]/den[idx]
        return amp[:,None]*basis[idx],alphas[idx],amp
    result=[]
    for name in ('inverse','logarithmic','power','inverse_plus_half'):
        def predict(data):
            if name=='logarithmic':
                return (data@coeff.T)@logarithmic.T
            if name=='inverse_plus_half':
                return (data@mixed_coeff.T)@mixed.T
            if name=='power':
                return power_fit(data)[0]
            amp=(data@precision).sum(axis=1)/precision.sum()
            return amp[:,None]*np.ones((1,len(x)))
        fitted=predict(means[None,:])[0]
        # Recenter seed-cluster draws to satisfy the fitted null before refitting.
        under_null=draws-means+fitted
        resid=under_null-predict(under_null)
        null_stats=((resid@precision)*resid).sum(axis=1)
        obs=(means-fitted)@precision@(means-fitted)
        if name in ('logarithmic', 'inverse_plus_half'):
            transform=coeff if name=='logarithmic' else mixed_coeff
            ab=transform@means
            draws_b=(draws@transform.T)[:,1]
            lo,hi=np.quantile(draws_b,[.025,.975])
            b=ab[1]
        elif name=='power':
            _,aa,_=power_fit(means[None,:]);b=aa[0]
            lo,hi=np.quantile(power_fit(draws)[1],[.025,.975])
        else:
            b=lo=hi=''
        amp_lo, amp_hi=np.quantile(predict(draws)[:,0], [.025,.975])
        result.append(dict(model=name,amplitude_at_512=fitted[0],amplitude_lo=amp_lo,amplitude_hi=amp_hi,beta_or_alpha=b,
                           parameter_lo=lo,parameter_hi=hi,lack_chisq=obs,
                           bootstrap_p=(1+np.count_nonzero(null_stats>=obs))/(len(draws)+1)))
    return result

def primary():
    fixed=load(ROOT/'results/frozen.csv')
    static=load(ROOT/'results/1c/static.csv')
    quad=load(ROOT/'results/1c/quadratic.csv')
    rows=[];results=[]
    for n,count in COUNTS.items():
        for typ in ('D','D_live'):
            scores=np.empty((count,6))
            for j,m in enumerate(WIDTHS):
                for seed in range(count):
                    k=n,m,seed
                    s=static[k]
                    dyn=float(s['X'])*(float(s['D'])-float(fixed[k][typ]))
                    scores[seed,j]=m*(float(quad[k]['quadratic_adjusted'])+dyn)/float(s['EX2'])
            draws=boot_means(scores)
            for j,m in enumerate(WIDTHS):
                lo,hi=np.quantile(draws[:,j],[.025,.975])
                rows.append(dict(n=n,m=m,readout=typ,seeds=count,m_shortfall=scores[:,j].mean(),m_lo=lo,m_hi=hi))
            for r in model_fit(scores.mean(axis=0),draws):
                results.append(dict(n=n,readout=typ,**r))
    save(ROOT/'results/frozen-quadratic.csv',rows)
    save(ROOT/'results/frozen-models.csv',results)

if __name__=='__main__':
    primary()
