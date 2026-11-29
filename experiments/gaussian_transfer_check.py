"""Verify the antithetic static identity from an independently mirrored kernel solve."""
import argparse
from pathlib import Path
import numpy as np
from gaussian_transfer import read
from static_activation import task_rows
from static_ntk import WIDTHS


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--directory',type=Path,default=Path('results'))
    opts=p.parse_args()
    initial=opts.directory/'activation-flow-smooth-pilot.csv'
    reverse=opts.directory/'activation-flow-softplus2-readout-reversed.csv'
    forward,flipped=read([initial]),read([reverse])
    for seed in (0,1):
        # A mirrored network of total width 2m has the same empirical kernel
        # as the original m draws; its static prediction omits f0 exactly.
        rows=task_rows(('softplus',2,seed,tuple(2*m for m in WIDTHS),(3,5,7),8192,True))
        for row in rows:
            n=row['n']; k=seed,row['m']//2
            left=forward[n][k];right=flipped[n][k]
            for copy in ('slow','fast'):
                sign_average=(float(left['static_'+copy])+float(right['static_'+copy]))/2
                np.testing.assert_allclose(row['Z_'+copy],sign_average,atol=2e-12,rtol=0)
    print('Independent doubled-width mirrored solves match all 72 sign-paired per-copy static predictions')


if __name__=='__main__':
    main()
