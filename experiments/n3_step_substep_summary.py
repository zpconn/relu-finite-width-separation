"""Compare actual finer physical Heun substeps with the coarse-ladder estimate."""
import csv
from collections import defaultdict
from pathlib import Path
from n3_step_summary import stats


def main(folder):
    values=defaultdict(dict)
    for name in ['n3_step_ladder.csv','n3_step_substeps.csv']:
        with (folder/name).open() as f:
            for row in csv.DictReader(f):
                m,seed=int(row['m']),int(row['seed'])
                if m not in (2**23,2**25) or seed not in (24,25,26) or row['target']!='1+cos' or row['stop']!='tight':
                    continue
                key=(m,seed,int(round(1/float(row['step']))))
                values[key][row['tau']]=float(row['adjusted'])-9*m**.5*float(row['terminal_projection'])
    pairs={key:v['2.0']-v['0.5'] for key,v in values.items()}
    for m,seed,inv_h in list(pairs):
        if m==2**25:
            pairs['8M32M_intercept',seed,inv_h]=2*pairs[m,seed,inv_h]-pairs[2**23,seed,inv_h]
    with (folder/'n3_step_substep_summary.csv').open('w',newline='') as f:
        wr=csv.writer(f);wr.writerow(['width','metric','n_seeds','mean','se','lo','hi'])
        for m in [2**23,2**25,'8M32M_intercept']:
            measures=defaultdict(list)
            for s in (24,25,26):
                a,b,c,d,e=[pairs[m,s,k] for k in [64,128,256,512,1024]]
                for name,val in [('1_512_minus_1_256',d-c),('1_1024_minus_1_512',e-d),
                                 ('1_1024_minus_1_64',e-a),('1_1024_minus_forecast',e-(c+.75*(c-b))),
                                 ('linear_zero_minus_1_64',2*e-d-a)]:
                    measures[name].append(val)
            for name,obs in measures.items():
                wr.writerow([m,name,*stats(obs)])


if __name__=='__main__':
    main(Path('results-next'))
