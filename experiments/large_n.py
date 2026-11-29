"""Closed large-grid coefficient and finite-grid bounds in the one-face model."""
import argparse
import csv
from pathlib import Path

import numpy as np


def continuum(tau):
    lam0 = (2 + tau) / np.pi**2
    lam1 = (1 + tau) / 8
    if lam0 <= lam1:
        raise ValueError('the no-reversal argument requires the DC mode to decay faster')
    return tau**2 / (2*np.pi**2*lam1*(lam0+lam1))


def one_rate(n, tau):
    """Normalized coefficient sqrt(m) N (Y-Z) for 1+cos, unconditional in a face.

    Return finite-N lower and upper bounds allowing arbitrary Clarke choices on
    slow faces, plus the exact unnormalized N² constant-target coefficient.
    """
    if n < 3 or n % 2 == 0:
        raise ValueError('n must be odd and at least 3')
    theta = 2*np.pi*np.arange(n)/n
    angle = 2*np.pi*np.minimum(np.arange(n), n-np.arange(n))/n
    c = np.cos(theta)
    k = (np.sin(angle) + (1+tau)*(np.pi-angle)*np.cos(angle))/(2*np.pi)
    lam0, lam1 = k.mean(), k@c/n
    b = (2+tau)/(np.pi**2*lam0)
    exact_sum = 0.
    uncertain = 0.
    bad = 0
    for direction in (-1, 1):
        ambient = (c + direction*np.tan(np.pi/n)*np.sin(theta)/n)/4
        # Bound max |A/B + cos(theta_i)| for all t from its two endpoints.
        amp = np.maximum(abs(c),abs(1+c))
        safe = abs(ambient) > amp/(2*n) + 1e-14
        if lam0 < lam1:
            # A/B eventually grows unbounded; use the global envelope for every face.
            safe[:] = False
            amp = 1 + abs(c)
        exact = abs(ambient) * (1/(lam1*(lam0+lam1)) + c/(2*lam1**2))
        vmax = abs(ambient) + amp/(2*n)
        error = (4*n*abs(ambient) + amp)*vmax/(2*min(lam0, lam1)**2)
        exact_sum += np.sum(exact[safe])
        uncertain += np.sum(error[~safe])
        bad += np.count_nonzero(~safe)
    factor = b*tau**2/(np.pi*2*n)
    return (factor*(exact_sum-uncertain), factor*(exact_sum+uncertain), bad,
            b*tau**2/(8*np.pi*lam0**2))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--grids', type=int, nargs='+', default=(3,5,7,9,11,15,31,63,127,255,511,1023,2047))
    p.add_argument('--output', type=Path, default=Path('results/large-n-bounds.csv'))
    args=p.parse_args()
    with args.output.open('w', newline='') as f:
        w = csv.writer(f)
        w.writerow(('n','normalized_paired_lower','normalized_paired_upper','exceptional_orientations','constant_target_paired','normalized_paired_limit'))
        for n in args.grids:
            low, high = one_rate(n,.5), one_rate(n,2.)
            w.writerow((n, high[0]-low[1], high[1]-low[0], high[2], high[3]-low[3], continuum(2.)-continuum(.5)))
    for tau in (.5,1.,2.):
        print(f'tau={tau:g} limiting normalized single-copy shift {continuum(tau):.12f}')


if __name__ == '__main__':
    main()
