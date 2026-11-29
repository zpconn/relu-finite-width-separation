"""Signed total inference on independent seeds 8–95 for four unresolved smooth cases."""
import argparse
import csv
from pathlib import Path

from static_mirror_summary import load, records
from static_ntk import write_rows

DESIGN = [('softplus',2,5),('softplus',5,5),('gelu',0,5),('gelu',0,7)]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--directory',type=Path,default=Path('results'))
    opts=p.parse_args()
    root=opts.directory
    stat=load(root/'1c/static_mirror_smooth.csv')
    first=load(root/'activation-flow-mirrored.csv')
    rest=load(root/'activation-flow-mirrored-holdout.csv')
    with (root/'static-mirror-smooth-prefactors.csv').open() as f:
        pref={(r['activation'],float(r['param']),int(r['n'])):float(r['paired_shortfall']) for r in csv.DictReader(f)}
    for base in (8,0):
        srows,frows={},{}
        label='holdout' if base==8 else 'pooled'
        for k in DESIGN:
            inp=dict(rest[k])
            if base==0:
                assert not (inp.keys() & first[k].keys())
                inp.update(first[k])
            srows[k]={(i-base,m):v for (i,m),v in stat[k].items() if i>=base}
            frows[k]={(i-base,m):v for (i,m),v in inp.items()}
        cells,fits=records(srows,frows,96-base,96-base,pref,DESIGN)
        write_rows(root/f'static-mirror-smooth-{label}-cells.csv',cells)
        write_rows(root/f'static-mirror-smooth-{label}-fits.csv',fits)


if __name__=='__main__':
    main()
