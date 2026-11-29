"""Direct nonlinear, prescribed-drive measurement of a logarithmic shell residue."""
import argparse
import csv
from pathlib import Path

import numpy as np
from nonlinear_constant import LD, PI, nodes
from nonlinear_particles import bind


def azimuth_rule(n, ratio, band_order):
    width = min(PI / (2*n), 10 * ratio)
    offsets = width * np.array([0, .0625, .125, .25, .5, 1], dtype=LD)
    cuts = np.unique(np.concatenate([offsets, PI/n - offsets[::-1]]))
    angles, weights = [], []
    for k in range(2*n):
        sector = PI/2 + k*PI/n
        for left, right in zip(cuts, cuts[1:]):
            raw, weight = nodes(band_order if left < width or right > PI/n-width else 16)
            angles.extend(sector + left + (right-left)*raw)
            weights.extend((right-left)*weight/(2*PI))
    return np.asarray(angles), np.asarray(weights)


def endpoint(fn, tau, ratio, radius, target, band_order, step):
    n = 3
    eps = radius * ratio
    angle = np.arange(n, dtype=LD)*2*PI/n
    grid = np.column_stack((np.cos(angle), np.sin(angle)))
    distance = np.minimum(angle, 2*PI-angle)
    kernel = (np.sin(distance)+(1+tau)*(PI-distance)*np.cos(distance))/(2*PI)
    l0, l1 = kernel.mean(), np.mean(kernel*grid[:, 0])
    final = 48/min(l0, l1)
    harmonic = grid[:, 0] if target == '1+cos' else np.zeros(n, dtype=LD)
    phi, weights = azimuth_rule(n, ratio, band_order)
    unit = np.column_stack((np.cos(phi), np.sin(phi)))
    pairs = len(weights)
    initial = np.column_stack((np.ones(pairs, dtype=LD), radius*unit))
    state = np.concatenate((initial, initial)).copy()
    state[pairs:, 0] = -1
    faces = np.full(2*pairs, -1, dtype=np.int32)
    t = LD(0)
    while t < final:
        h = min(step*(1+t/10), final-t)
        c0 = -np.exp(-l0*t)*np.expm1(-l0*h)/l0
        c1 = -np.exp(-l1*t)*np.expm1(-l1*h)/l1
        drive = np.ascontiguousarray((c0+c1*harmonic)/n)
        status = fn(n, 2*pairs, eps, tau, 1, grid, drive, state, faces)
        if status:
            raise ArithmeticError(f'nonlinear particle status {status} at {t}')
        t += h
    # Use exactly the same angular rule and the same finite terminal time in
    # the first variation. Neither the face formula nor its kappa is an input.
    integrated = (-np.expm1(-l0*final)/l0 - harmonic*np.expm1(-l1*final)/l1)/n
    linear = (radius**2 + tau)/PI * (weights @ (np.maximum(unit @ grid.T, 0) @ integrated))
    positive, negative = state[:pairs], state[pairs:]
    rp = np.hypot(positive[:, 1], positive[:, 2])
    rm = np.hypot(negative[:, 1], negative[:, 2])
    dr = np.sum((positive[:, 1:]-negative[:, 1:])*(positive[:, 1:]+negative[:, 1:]), axis=1)/(rp+rm)
    circle = weights @ ((positive[:, 0]-1)*rp + (negative[:, 0]+1)*rm + dr)/(2*PI*eps)
    residue = 3*n*n*(circle-linear)/ratio**2
    return float(residue)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--library', type=Path, required=True)
    p.add_argument('--output', type=Path, default=Path('results-next/n3-log-shell.csv'))
    args = p.parse_args()
    fn = bind(args.library)
    # Hold other settings fixed when changing shell radius, angular order or
    # timestep. Two additional configurations refine all integration settings.
    cases = [(LD('.001'), 24, LD('.25')), (LD('.01'), 24, LD('.25')),
             (LD('.001'), 48, LD('.25')), (LD('.001'), 24, LD('.125')),
             (LD('.001'), 64, LD('.0625')), (LD('.0003'), 96, LD('.03125'))]
    with args.output.open('w', newline='') as stream:
        writer = None
        for radius, order, step in cases:
            for target in ('constant', '1+cos'):
                for k in range(10):
                    ratio = LD('.04') / 2**k
                    values = [endpoint(fn, tau, ratio, radius, target, order, step) for tau in (.5, 2.)]
                    for rate, value in zip(('0.5', '2.0', 'paired'), values + [values[1]-values[0]]):
                        row = dict(radius=float(radius), band_order=order, step=float(step), target=target,
                                   epsilon_over_radius=float(ratio), rate=rate, shell_residue=value)
                        if writer is None:
                            writer = csv.DictWriter(stream, fieldnames=row)
                            writer.writeheader()
                        writer.writerow(row)
                    stream.flush()


if __name__ == '__main__':
    main()
