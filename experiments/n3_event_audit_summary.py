"""Pair release, horizon, and multi-face endpoint audits within original seed families."""
import argparse
import csv
from pathlib import Path
import numpy as np
from scipy.stats import t


def records(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def save(path,rows):
    with path.open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=rows[0]);writer.writeheader();writer.writerows(rows)


def horizon(directory):
    groups={}
    for row in records(directory/'n3_event_audit.csv'):
        design=int(row['m']),int(row['seed']),row['target']
        group=groups.setdefault(design,{})
        group[int(row['release']),row['stop'],float(row['tau'])]=row
    output=[]
    for (m,seed,target),group in sorted(groups.items()):
        assert len(group)==8
        def paired(field,release=0,stop='primary',absolute=False):
            fast,slow=[float(group[release,stop,tau][field]) for tau in (2.,.5)]
            return fast+slow if absolute else fast-slow
        base=paired('scaled_motion')
        output.append(dict(m=m,seed=seed,target=target,continued_delta=paired('scaled_motion',stop='continued')-base,
                           origin_outgoing_delta=paired('scaled_motion',release=1)-base,
                           negative_repeller_delta=paired('scaled_motion',release=2)-base,
                           primary_to_H_bound=paired('continuation_to_H_scaled_bound',absolute=True),
                           t192_to_H_bound=paired('continuation_to_H_scaled_bound',stop='continued',absolute=True),
                           primary_distinct_contact=int(paired('distinct_face_neurons',absolute=True)),
                           primary_multiple_face=int(paired('multiple_face_neurons',absolute=True)),
                           primary_origin_hits=int(paired('origin_hits',absolute=True)),
                           primary_repelling=int(paired('repelling_decisions',absolute=True)),
                           multi_motion=paired('multi_signed'),multi_absolute=paired('multi_absolute',absolute=True),
                           origin_motion=paired('origin_signed'),origin_absolute=paired('origin_absolute',absolute=True)))
    save(directory/'n3_event_audit_summary.csv',output)
    for target in ('constant','1+cos'):
        sub=[r for r in output if r['target']==target]
        for key in ('continued_delta','origin_outgoing_delta','negative_repeller_delta','primary_to_H_bound','t192_to_H_bound','multi_motion','multi_absolute'):
            print(target,key,max(abs(r[key]) for r in sub))


def multiface(directory):
    groups={}
    for row in records(directory/'n3_event_multiface.csv'):
        groups[int(row['seed']),int(row['m']),float(row['tau'])]=row
    output=[]
    for seed in range(24,36):
        row=dict(seed=seed)
        for prefix,field in (('motion','projected_pair_motion'),('one_face','pair_one_face_control'),('excess','uncontrolled_pair_motion')):
            for width,name in ((8388608,'8m'),(33554432,'32m')):
                row[f'{prefix}_{name}']=float(groups[seed,width,2.][field])-float(groups[seed,width,.5][field])
            row[f'{prefix}_intercept']=2*row[f'{prefix}_32m']-row[f'{prefix}_8m']
        output.append(row)
    save(directory/'n3_event_multiface_summary.csv',output)
    for field in ('motion_intercept','one_face_intercept','excess_8m','excess_32m','excess_intercept'):
        a=np.array([r[field] for r in output]);ci=t.ppf(.975,len(a)-1)*a.std(ddof=1)/np.sqrt(len(a));print(field,a.mean(),a.mean()-ci,a.mean()+ci)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--directory',type=Path,default=Path('results-next'));args=p.parse_args()
    horizon(args.directory);multiface(args.directory)
