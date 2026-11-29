"""Matched event versus physical-time Heun contrasts; units sqrt(m) N² (fast minus slow)."""
import argparse
import csv
import math
from pathlib import Path


def pairs(paths,event):
    values={}
    for path in paths:
        with path.open() as f:
            for r in csv.DictReader(f):
                if r['target']!='1+cos' or (not event and r['stop']!='primary'):continue
                key=int(r['m']),int(r['seed']),float(r['step'])
                correction=float(r['projection']) if event else -float(r['terminal_projection'])
                tau=float(r['tau'])
                row=values.setdefault(key,{})
                if tau in row: raise ValueError(f'duplicate {key} tau={tau}')
                row[tau]=float(r['Y'])+correction
    return {key:9*math.sqrt(key[0])*(v[2]-v[.5]) for key,v in values.items() if set(v)=={.5,2.}}


def summarize(directory):
    ev=pairs([directory/'n3_event_finite.csv',directory/'n3_event_fine.csv'],True)
    heun=pairs([directory/'n3_step_ladder.csv'],False)
    output=[]
    for m in [131072,524288,8388608,33554432]:
        for seed in (24,25,26):
            def at(rows,h):return rows[m,seed,h]
            coarse,medium,fine=[at(ev,1/k) for k in (8,16,32)]
            tiny=ev.get((m,seed,1/128));best=fine if tiny is None else tiny
            output.append(dict(n=3,m=m,seed=seed,event_16_minus_8=medium-coarse,event_32_minus_16=fine-medium,
                               event_128_minus_32='' if tiny is None else tiny-fine,
                               best_event_h=1/32 if tiny is None else 1/128,
                               event_minus_heun64=best-at(heun,1/64),event_minus_heun128=best-at(heun,1/128),
                               event_minus_heun256=best-at(heun,1/256)))
    with (directory/'n3_event_comparison.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=output[0]);w.writeheader();w.writerows(output)
    for s in (24,25,26):
        selected={row['m']:row for row in output if row['seed']==s}
        delta=2*selected[33554432]['event_minus_heun64']-selected[8388608]['event_minus_heun64']
        print(f'seed {s} two-width intercept correction to Heun 1/64: {delta:+.8f}')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory',type=Path,default=Path('results-next'))
    summarize(parser.parse_args().directory)
