"""Shared-exponent fits across grids with separate signed amplitudes.

Replicates resample each seed's entire contribution to every grid and width.
Separate strata preserve the varying seed counts in the prescribed design.
"""
import argparse
import csv
from collections import defaultdict
import numpy as np
from activation_inference import WIDTHS, load, matrix, save, verify


def stack_seeds(flow, anchors, endpoint, prefactors=None):
    ns=sorted(flow)
    terms=[{} for _ in ns]
    strata=defaultdict(list)
    cohort=sorted(set().union(*flow.values(), *anchors.values()))
    for seed in cohort:
        membership=tuple((seed in flow[n],seed in anchors[n]) for n in ns)
        strata[membership].append(seed)
    for i,n in enumerate(ns):
        group,static=flow[n],anchors[n]
        verify(group)
        verify(static)
        fseeds=list(sorted(group))
        sseeds=list(sorted(static))
        x,d,d0=[matrix(group,fseeds,k) for k in ('X','D','D_static')]
        if endpoint=='H':
            d=n*n*(matrix(group,fseeds,'mean_H_slow')-matrix(group,fseeds,'mean_H_fast'))
        ex2=float(static[sseeds[0]][WIDTHS[0]]['EX2'])
        training=x*(d0-d)/ex2
        anchors_s=matrix(static,sseeds,'controlled_shortfall')
        if prefactors is not None:
            anchors_s=anchors_s + prefactors[n]/WIDTHS-matrix(static,sseeds,'diagonal_score')
        for seed,term in zip(sseeds,anchors_s):
            terms[i][seed]=term/len(sseeds)
        for seed,term in zip(fseeds,training):
            terms[i][seed]=terms[i].get(seed,0)+term/len(fseeds)
    boot=np.zeros((2049,len(ns),6))
    rng=np.random.default_rng(509829)
    for seeds in strata.values():
        rows=np.stack([[g.get(s,np.zeros(6)) for g in terms] for s in seeds])
        boot[0]+=rows.sum(axis=0)
        # Multiplicities are shared between every activation-specific grid.
        counts=rng.multinomial(len(seeds),np.ones(len(seeds))/len(seeds),size=len(boot)-1)
        boot[1:]+=(counts @ rows.reshape(len(seeds),-1)).reshape(-1,len(ns),6)
    return boot


def fit(boot,start):
    widths=WIDTHS[start:]
    data=boot[:,:,start:]*widths
    # Weight the grid/width cells by their measured marginal precision.
    # The seed-cluster bootstrap, below, carries their joint sampling dependence.
    w=1/np.var(data[1:],axis=0,ddof=1)
    alphas=np.linspace(-1,3,801)
    basis=(widths[None,:]/widths[0])**(1-alphas[:,None])
    variance=(w @ (basis*basis).T)
    def fitting(cube):
        dots=np.einsum('rnm,am,nm->rna',cube,basis,w,optimize=True)
        scores=np.sum(dots*dots/variance,axis=1)
        best=scores.argmax(axis=1)
        raw=np.sum(cube*cube*w,axis=(1,2))
        errors=np.maximum(raw[:,None]-scores,0)
        return best,errors
    best,errors=fitting(data)
    rows=[]
    for name,ix in [('free',best[0]),('half',300),('inverse',400)]:
        alpha=alphas[ix]
        shape=basis[ix]
        amps=np.sum(data[0]*shape*w,axis=1)/np.sum(shape**2*w,axis=1)
        model=amps[:,None]*shape
        _,null=fitting((data[1:]-data[0])+model)
        null_scores=null.min(axis=1) if name=='free' else null[:,ix]
        p=(1+np.count_nonzero(null_scores>=errors[0,ix]))/len(data)
        lo,hi=np.quantile(alphas[best[1:]],[.025,.975])
        rows.append(dict(model=name,alpha=alpha,alpha_lo=lo if name=='free' else '',
                         alpha_hi=hi if name=='free' else '',lack_p=p,stat=errors[0,ix],
                         **{f'scaled_amp_{i}':b for i,b in zip((3,5,7),amps)}))
    return rows


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs',nargs='+')
    p.add_argument('--anchors',default='results/1c/static_activation.csv')
    p.add_argument('--endpoint',choices=('H','interpolation'),default='interpolation')
    p.add_argument('--mirrored-prefactors',help='Use analytic diagonal centering for mirrored initialization only')
    p.add_argument('--output',default='results/activation-family.csv')
    args=p.parse_args()
    raw,static=load(args.inputs),load([args.anchors])
    coeff={}
    if args.mirrored_prefactors:
        with open(args.mirrored_prefactors) as f:
            coeff={(r['activation'],float(r['param']),int(r['n'])):float(r['paired_shortfall'])
                   for r in csv.DictReader(f)}
    out=[]
    for a,b in sorted({k[:2] for k in raw}):
        sets={n:raw[a,b,n] for n in (3,5,7)}
        boot=stack_seeds(sets,{n:static[a,b,n] for n in sets},args.endpoint,
                         {n:coeff[a,b,n] for n in sets} if coeff else None)
        for j in (0,2):
            for fitrow in fit(boot,j):
                out.append(dict(activation=a,param=b,min_width=WIDTHS[j],**fitrow))
    save(args.output,out)


if __name__=='__main__':
    main()
