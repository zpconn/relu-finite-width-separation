"""Measure the constant-target logarithm from independent nonlinear endpoints."""
import argparse
import csv
from pathlib import Path

import numpy as np
from nonlinear_constant import LD, PI, interval, run


def geometric_rule(order, scale):
    # Resolve every radial decade between the gate kick and the bulk. The
    # symmetric cap also resolves the small initial readouts at the other pole.
    half = PI / 4
    width = min(LD(scale) / 32, half)
    left = [LD(0)]
    while width < half:
        left.append(width)
        width *= 2
    edges = np.asarray(left + [half] + [PI/2 - x for x in reversed(left)], dtype=LD)
    theta, weights = interval(order, edges[:-1], edges[1:])
    return theta.ravel(), (weights * np.sin(theta)).ravel()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--order', type=int, nargs='+', default=[16, 32, 48])
    parser.add_argument('--depth', type=int, default=13)
    parser.add_argument('--output', type=Path, default=Path('results-next/n3-log-constant-check.csv'))
    args = parser.parse_args()
    with args.output.open('w', newline='') as stream:
        writer = None
        for order in args.order:
            history = []
            for level in range(args.depth + 1):
                epsilon = 0.008 / 2**level
                current = [run(3, tau, epsilon, order, geometric_rule) for tau in (.5, 2.)]
                shifts = np.array([row['scaled_shift'] for row in current])
                shifts = np.append(shifts, shifts[1] - shifts[0])
                history.append(shifts)
                # Three successive endpoints eliminate both the unknown leading
                # coefficient and the plain term linear in epsilon.
                if level >= 2:
                    value = -(history[-3] - 3*history[-2] + 2*history[-1]) / (2*epsilon*np.log(2))
                for j, rate in enumerate(('0.5', '2.0', 'paired')):
                    row = dict(order=order, level=level, epsilon=epsilon, rate=rate,
                               scaled_endpoint=shifts[j], log_divided_difference=value[j] if level >= 2 else '')
                    if writer is None:
                        writer = csv.DictWriter(stream, fieldnames=row)
                        writer.writeheader()
                    writer.writerow(row)
                stream.flush()


if __name__ == '__main__':
    main()
