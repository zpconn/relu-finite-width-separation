"""Annular logarithmic terms from the Gaussian polar density and the exact circle readout.

The bulk term uses constant-mask translations. The face terms use the scalar
terminal positions, independently of any finite-network endpoints.
"""
import argparse
import csv
from math import cos, pi, sin
from pathlib import Path

import numpy as np
from scipy.integrate import quad

from boundary_transport import grid_kernel
from boundary_transport_precision import face_model


def log_terms(n, tau, target):
    angles, l0, l1 = grid_kernel(n, tau)
    grid = np.column_stack((np.cos(angles), np.sin(angles)))
    integrated = np.ones(n) / l0
    if target == '1+cos':
        integrated += grid[:, 0] / l1
    # A unit positive readout gives kick epsilon*B in each angular sector.
    bulk_integral = 0.
    for k in range(2 * n):
        lo = pi/2 + k*pi/n
        hi = lo + pi/n
        middle = (hi + lo)/2
        mask = grid @ np.array([cos(middle), sin(middle)]) > 0
        B = tau * (integrated[mask] @ grid[mask]) / n

        def bulk(phi):
            parallel = B[0]*cos(phi) + B[1]*sin(phi)
            transverse = -B[0]*sin(phi) + B[1]*cos(phi)
            return parallel * transverse**2

        bulk_integral += quad(bulk, lo, hi, epsabs=1e-13)[0]
    # Divide by 2*pi for uniform azimuth, 2*pi for mirroring and the readout.
    bulk_log = -3 * n*n * bulk_integral / (4*pi*pi)
    curvature, tangent = 0., 0.
    for i in range(n):
        for direction in (-1, 1):
            phases, _, cuts = face_model(n, tau, target, i, direction)
            free = [sum(p.displace(side, p.begin, p.end) for p in phases)
                    for side in (0, 1)]

            def face(z, terms):
                end = []
                for branch in (1, -1):
                    value = z
                    for phase in phases:
                        value = phase.step(value, branch)
                    end.append(value)
                plus, minus = end
                if terms == 'curvature':
                    return (plus-z)**2 - (minus-z)**2
                return 2*z*(plus-minus-2*free[int(z > 0)])

            for a, b in zip(cuts, cuts[1:]):
                if b-a < 1e-13:
                    continue
                curvature += quad(face, a, b, args=('curvature',), epsabs=1e-11)[0]
                tangent += quad(face, a, b, args=('tangent',), epsabs=1e-11)[0]
    factor = 3*n*n*tau**3/(8*pi*pi)
    return dict(bulk=bulk_log, face_sagitta=factor*curvature,
                sagitta=bulk_log+factor*curvature, tangent=factor*tangent,
                total=bulk_log+factor*(curvature+tangent))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path('results-next/n3-radial-log.csv'))
    args = parser.parse_args()
    with args.output.open('w', newline='') as stream:
        writer = None
        for target in ('1+cos', 'constant'):
            slow = log_terms(3, .5, target)
            fast = log_terms(3, 2., target)
            for label, terms in [('0.5', slow), ('2.0', fast),
                                 ('paired', {k: fast[k]-slow[k] for k in slow})]:
                row = dict(n=3, target=target, rate=label, **terms)
                if writer is None:
                    writer = csv.DictWriter(stream, fieldnames=row)
                    writer.writeheader()
                writer.writerow(row)


if __name__ == '__main__':
    main()
