"""Paired critical-width tail decomposition and signed frozen-tangent high-mode projections."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path
import numpy as np
from scipy.stats import t


def read(path):
    with path.open() as f:return list(csv.DictReader(f))


def save(path,rows):
    with path.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)


def families(rows):
    groups=defaultdict(dict)
    for r in rows:groups[int(r['n']),int(r['ratio']),int(r['seed'])][r['stage'],float(r['tau'])]=r
    output=[]
    for (n,ratio,seed),g in sorted(groups.items()):
        def pair(label,field):return float(g[label,.5][field])-float(g[label,2.][field])
        sf=float(g['stop',.5]['alpha_limit'])-n*n*pair('stop','Y');c=float(g['stop',.5]['alpha_limit'])
        G=pair('stop','grid_error_n2')
        for label in ('0','1','2','3','4','5','stop'):
            if (label,.5) not in g or (label,2.) not in g:continue
            observed=pair(label,'alias');pres=pair(label,'prescribed_alias');late=pair('stop','alias')-observed
            identity=sf-(c-observed-late-G);assert abs(identity)<1e-9
            freeze=dict((k,pair(label,'frozen_future_'+k)) for k in ('target','even_high','odd_high'))
            adjustment=pair(label,'frozen_terminal_adjustment')
            out=dict(n=n,ratio=ratio,seed=seed,stage=label,time=('stop' if label=='stop' else float(g[label,.5]['time'])),
                     paired_shortfall=sf,actual_minus_prescribed=observed-pres,late_alias=late,grid_terminal=G,
                     late_plus_grid=late+G,identity_error=identity,frozen_total=sum(freeze.values()),frozen_target=freeze['target'],
                     frozen_even_high=freeze['even_high'],frozen_odd_high=freeze['odd_high'],
                     terminal_frozen_adjustment=adjustment,moving_remainder=late-sum(freeze.values())-adjustment)
            for k in ('target','even_high','odd_high'):
                out['rate_'+k]=pair(label,'alias_rate_'+k)
                out['max_rms_'+k]=max(float(g[label,t]['rms_'+k]) for t in (.5,2.))
            output.append(out)
    return output


def summarize(rows):
    groups=defaultdict(list)
    for r in rows:groups[r['n'],r['ratio'],r['stage']].append(r)
    output=[]
    for (n,c,stage),rs in sorted(groups.items()):
        d=dict(n=n,ratio=c,stage=stage,time=rs[0]['time'],seeds=len(rs))
        for key in rs[0]:
            if key in ('n','ratio','seed','stage','time'):continue
            a=np.array([v[key] for v in rs]);d[key]=a.mean()
            if key in ('late_plus_grid','actual_minus_prescribed','frozen_total','frozen_even_high','frozen_odd_high','moving_remainder'):
                if len(a)>1:
                    ci=t.ppf(.975,len(a)-1)*a.std(ddof=1)/np.sqrt(len(a))
                    d[key+'_lo']=a.mean()-ci;d[key+'_hi']=a.mean()+ci
                else:
                    d[key+'_lo']=None;d[key+'_hi']=None
        output.append(d)
    return output


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--directory',type=Path,default=Path('results-next'))
    directory=parser.parse_args().directory
    main=families(read(directory/'critical-tail-audit.csv'));refined=families(read(directory/'critical-tail-audit-refined.csv'))
    save(directory/'critical-tail-audit-summary.csv',summarize(main))
    index={(v['n'],v['ratio'],v['stage'],v['seed']):v for v in main}
    diffs=[]
    for r in refined:
        key=(r['n'],r['ratio'],r['stage'],r['seed']);q=index[key]
        diffs.append(dict(n=r['n'],ratio=r['ratio'],stage=r['stage'],time=r['time'],seed=r['seed'],
                          **{k:r[k]-q[k] for k in ('late_plus_grid','paired_shortfall','actual_minus_prescribed','frozen_total','moving_remainder')}))
    save(directory/'critical-tail-audit-refinement-summary.csv',summarize(diffs))


if __name__=='__main__':main()
