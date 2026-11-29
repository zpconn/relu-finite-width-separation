"""Reconstruct Tables 5/6 from release records and test the final-interval dip."""
import argparse
import csv
import hashlib
from pathlib import Path

from predecessor_path import predecessor_checkout
import numpy as np

COUNTS = {3: 200, 5: 128, 7: 96, 9: 64, 11: 48}
WIDTHS = 512 * 4 ** np.arange(6)


def records(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))


def interval(samples):
    return np.quantile(samples, [0.025, 0.975])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('release', nargs='?', type=Path, help='Path to the layer-rate-bias Git checkout')
    parser.add_argument('--output', type=Path, default=Path('predecessor_reference.csv'))
    args = parser.parse_args()
    args.release = predecessor_checkout(args.release)
    root = args.release / 'layer-rates'
    path = root / 'width-runs.csv'
    if hashlib.sha256(path.read_bytes()).hexdigest() != '94fc8b8b38da4870f58f848d8eaa2d6a8199f45fc8bc423f635367c11a2d92e7':
        raise ValueError('The raw data differ from the cited release')
    runs = records(path)
    source = {int(row['n']): row for row in records(root / 'width-trends.csv')}
    local_ref = {(int(row['n']), int(row['width_low'])): row for row in records(root / 'width-local-exponents.csv')}
    width_ref = {(int(row['n']), int(row['m'])): row for row in records(root / 'width-summary.csv')}
    output = []
    for n, count in COUNTS.items():
        data = sorted((row for row in runs if int(row['n']) == n), key=lambda r: (int(r['m']), int(r['seed'])))
        assert [(int(row['m']), int(row['seed'])) for row in data] == [(m, seed) for m in WIDTHS for seed in range(count)]
        # Derive c directly from the constant-eigenmode row sum of the circulant Gram.
        theta = 2 * np.pi * np.minimum(np.arange(n), n - np.arange(n)) / n
        def weight(tau):
            first_row = (np.sin(theta) + (1 + tau) * (np.pi - theta) * np.cos(theta)) / (2 * np.pi)
            return (2 + tau) / (np.pi**2 * first_row.mean())
        coeff = n**2 * (weight(0.5) - weight(2.0))
        def field(key):
            return np.array([float(row[key]) for row in data]).reshape(len(WIDTHS), count)
        d = n**2 * (field('mean_slow') - field('mean_fast'))
        np.testing.assert_allclose(d, field('D'), rtol=0, atol=1e-12)
        np.testing.assert_allclose(coeff, field('c'), rtol=0, atol=1e-12)
        x = field('X')
        shortfall = coeff - (x * d).sum(axis=1) / (x**2).sum(axis=1)
        idx = np.random.default_rng(723492).integers(count, size=(4096, count))
        # Avoid retaining 6 × 4096 × 200 temporary arrays simultaneously.
        boot = np.stack([coeff - (dd * xx)[idx].sum(axis=-1) / (xx**2)[idx].sum(axis=-1) for dd, xx in zip(d, x)], axis=-1)
        trend = -np.polyfit(np.log(WIDTHS), np.log(shortfall), 1)[0]
        np.testing.assert_allclose(trend, float(source[n]['alpha']), rtol=0, atol=1e-11)
        bootfit = -np.polyfit(np.log(WIDTHS), np.log(boot).T, 1)[0]
        np.testing.assert_allclose(interval(bootfit), [float(source[n][k]) for k in ('alpha_low', 'alpha_high')], atol=1e-11, rtol=0)
        loc = -np.diff(np.log(shortfall)) / np.log(4)
        bootloc = -np.diff(np.log(boot), axis=1) / np.log(4)
        for j, m in enumerate(WIDTHS):
            ref = width_ref[n, m]
            np.testing.assert_allclose([shortfall[j], *interval(boot[:, j])], [float(ref[k]) for k in ('shortfall', 'shortfall_low', 'shortfall_high')], atol=1e-11, rtol=0)
            if j < len(loc):
                ref = local_ref[n, m]
                np.testing.assert_allclose([loc[j], *interval(bootloc[:, j])], [float(ref[k]) for k in ('alpha', 'alpha_low', 'alpha_high')], atol=1e-11, rtol=0)
        dip = loc[-1] - loc[-2]
        dip_low, dip_high = interval(bootloc[:, -1] - bootloc[:, -2])
        end_lo, end_hi = interval(boot[:, -1])
        output.append(dict(n=n, seeds=count, c=coeff, alpha=trend, shortfall_end=shortfall[-1], shortfall_end_low=end_lo, shortfall_end_high=end_hi,
                           sqrt_m_shortfall_over_n=np.sqrt(WIDTHS[-1]) * shortfall[-1] / n,
                           alpha_penultimate=loc[-2], alpha_final=loc[-1], change=dip, change_low=dip_low, change_high=dip_high))
    with args.output.open('w', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=output[0])
        writer.writeheader()
        writer.writerows(output)


if __name__ == '__main__':
    main()
