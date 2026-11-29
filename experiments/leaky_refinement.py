"""Summarize per-seed step-halving effects on the scaled contrast in experiment 1B."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path
import numpy as np


def records(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))


def key(row):
    return int(row['n']), float(row['param']), int(row['m']), int(row['seed'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--main', type=Path, default=Path('results/leaky.csv'))
    parser.add_argument('--refined', type=Path, default=Path('results/leaky-refinement.csv'))
    parser.add_argument('--output', type=Path, default=Path('results/leaky-step-check.csv'))
    args = parser.parse_args()
    primary = {key(r): r for r in records(args.main)}
    changes = defaultdict(list)
    for row in records(args.refined):
        n, g, m, seed = key(row)
        other = primary[n, g, m, seed]
        if 2 * float(row['step']) != float(other['step']):
            raise ValueError('steps must differ by two')
        np.testing.assert_allclose(float(row['X']), float(other['X']), atol=1e-12, rtol=0)
        changes[n, g, m].append(float(row['D'])-float(other['D']))
    with args.output.open('w', newline='') as stream:
        writer = csv.writer(stream)
        writer.writerow(('n', 'gamma', 'm', 'seeds', 'rms_D_change', 'max_abs_D_change'))
        for design, ds in sorted(changes.items()):
            writer.writerow((*design, len(ds), np.linalg.norm(ds)/np.sqrt(len(ds)), np.max(np.abs(ds))))


if __name__ == '__main__':
    main()
