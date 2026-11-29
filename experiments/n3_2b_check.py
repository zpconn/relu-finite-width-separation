"""Audit registered high-width endpoints, termination and independent reductions."""
import argparse
import csv
import math
from itertools import product
from pathlib import Path
from statistics import mean

import numpy as np
import n3_step_stream as stream


WIDTHS = (2**27, 2**29, 2**31)
RATES = (.5, 2.)
MODELS = {str(m): (0,)*i + (1,) + (0,)*(2-i) for i, m in enumerate(WIDTHS)}
MODELS.update(two_width=(0, -1, 2), free_annular=(1, -4, 4))
CONTROL_COLUMNS = ('Z', 'linear_control', 'quadratic_control', 'flux', 'finite_center')


def index_probe(library):
    stream.setup(library)
    x = np.array([[1., 0.], [-.5, .8660254], [-.5, -.8660254]])
    row = np.array([[1., .5, .25]])
    y = np.array([2., .5, .5])
    for half in (2**30, 2**31 + 17, 2**32 + 1):
        if sum(size for _, size in stream.stream_chunks(half, 2**29)) != half:
            raise AssertionError(f'Python block count overflowed at {half}')
        handle = stream.LIB['new'](half, x, 24.)
        if not handle:
            raise AssertionError(f'Initialization failed at {half}')
        try:
            if stream.LIB['add'](handle, row, half + 1) != -2:
                raise AssertionError('Invalid 64-bit feed count was accepted')
            stream.checked(stream.LIB['add'](handle, row, 1), 'add')
            if stream.LIB['fit'](handle, y, .5, 1/256, 1, 1e-10) != -2:
                raise AssertionError('Incomplete 64-bit feed was accepted')
        finally:
            stream.LIB['free'](handle)


def endpoints(path, widths, seeds, denominator, selected_only=False):
    result = {}
    expected = set(product(widths, seeds, RATES))
    with path.open() as fp:
        for row in csv.DictReader(fp):
            key = int(row['m']), int(row['seed']), float(row['tau'])
            if selected_only and key not in expected:
                continue
            if key not in expected or key in result:
                raise ValueError(f'{path}: unexpected or duplicate key {key}')
            if (int(row['n']), row['target'], row['stop'], int(row['offset_pairs'])) != (3, '1+cos', 'tight', 0):
                raise ValueError(f'{path}: incorrect run settings at {key}')
            v = {k: float(val) for k, val in row.items() if k not in ('target', 'stop')}
            if not all(map(math.isfinite, v.values())) or v['step'] != 1/denominator:
                raise ValueError(f'{path}: nonfinite or unmatched step at {key}')
            rms = math.sqrt(sum(v[f'grid_error{i}']**2 for i in range(3))/3)
            if (abs(v['rms']-rms) > 1e-24 or not 0 < v['time'] <= 1027
                    or (v['rms'] > 1e-13 and v['time'] != 1027)):
                raise ValueError(f'{path}: invalid stopping record at {key}')
            if not 0 < v['near_pairs'] < key[0]//2 or v['cutoff'] not in (24, 48, 96, 192):
                raise ValueError(f'{path}: invalid gate partition at {key}')
            shells = [v[f'radial_{i}'] for i in range(12)]
            shell_error = abs(math.fsum(shells)-v['radial'])
            if shell_error > 3e-15*sum(map(abs, shells)) or v['tangent'] != v['Y']-v['radial']:
                raise ValueError(f'{path}: inconsistent population decomposition at {key}')
            adjusted = math.sqrt(key[0])*(9*(v['Y']-v['Z'])-v['linear_control']-v['quadratic_control'])-v['flux']+v['finite_center']
            if abs(adjusted-v['adjusted']) > 1e-12:
                raise ValueError(f'{path}: inconsistent control correction at {key}')
            v['projection'] = 9*math.sqrt(key[0])*v['terminal_projection']
            result[key] = v
    if expected != set(result):
        raise ValueError(f'{path}: missing {len(expected - set(result))} endpoint records')
    for m, seed in product(widths, seeds):
        slow, fast = (result[m, seed, tau] for tau in RATES)
        if (slow['near_pairs'], slow['cutoff']) != (fast['near_pairs'], fast['cutoff']):
            raise ValueError(f'{path}: unmatched initial partition at {(m, seed)}')
    return result


def width_diagnostic(rows, seeds, weights, field):
    return [sum(w*(rows[m, s, 2.][field]-rows[m, s, .5][field])
                for m, w in zip(WIDTHS, weights) if w) for s in seeds]


def save(path, rows):
    with path.open('w', newline='') as fp:
        writer = csv.DictWriter(fp, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


def check(folder):
    primary = endpoints(folder/'n3-width-2b.csv', WIDTHS, range(196, 260), 256)
    termination = []
    for denominator, n in ((256, 64), (512, 8), (1024, 4)):
        seeds = range(196, 196+n)
        rows = primary if denominator == 256 else endpoints(
            folder/f'n3-width-2b-h{denominator}.csv', WIDTHS, seeds, denominator)
        for key, row in rows.items():
            if any(row[c] != primary[key][c] for c in (*CONTROL_COLUMNS, 'near_pairs', 'cutoff')):
                raise ValueError(f'Inconsistent frozen draw at {key}, 1/{denominator}')
        for name, weights in MODELS.items():
            values = [r for (m, _, _), r in rows.items() if weights[WIDTHS.index(m)]]
            cap = [r for r in values if r['time'] == 1027]
            raw = width_diagnostic(rows, seeds, weights, 'adjusted')
            projection = width_diagnostic(rows, seeds, weights, 'projection')
            termination.append(dict(step=1/denominator, functional=name, seeds=n,
                endpoints=len(values), cap_endpoints=len(cap),
                above_tol=sum(r['rms'] > 1e-13 for r in values),
                max_rms=max(r['rms'] for r in values),
                max_scaled_projection=max(abs(r['projection']) for r in values),
                max_cap_scaled_projection=max((abs(r['projection']) for r in cap), default=0.),
                paired_mean=mean(raw), projection_corrected_mean=mean(raw)-mean(projection),
                correction=-mean(projection),
                max_abs_paired_correction=max(map(abs, projection))))
    save(folder/'n3-2b-termination.csv', termination)


def check_reductions(folder):
    primary = endpoints(folder/'n3-width-2b.csv', (2**31,), range(196, 198), 256, selected_only=True)
    reference = endpoints(folder/'n3-width-2b-reductions.csv', (2**31,), range(196, 198), 256)
    deltas = []
    for (m, seed, tau), row in reference.items():
        base = primary[m, seed, tau]
        if (row['near_pairs'], row['cutoff']) != (base['near_pairs'], base['cutoff']):
            raise ValueError(f'Independent replay changed the initial partition at {(seed,tau)}')
        scale = math.sqrt(m)
        deltas.append(dict(m=m, seed=seed, tau=tau, primary_time=base['time'], ref_time=row['time'],
            primary_rms=base['rms'], ref_rms=row['rms'],
            population_raw=9*scale*(base['Y']-base['Z']),
            population_delta=9*scale*(row['Y']-base['Y']),
            linear_raw=scale*base['linear_control'], linear_delta=scale*(row['linear_control']-base['linear_control']),
            quadratic_raw=scale*base['quadratic_control'], quadratic_delta=scale*(row['quadratic_control']-base['quadratic_control']),
            flux_raw=base['flux'], flux_delta=row['flux']-base['flux'],
            finite_center_delta=row['finite_center']-base['finite_center'],
            adjusted_raw=base['adjusted'], adjusted_delta=row['adjusted']-base['adjusted'],
            corrected_delta=(row['adjusted']-row['projection'])-(base['adjusted']-base['projection'])))
    save(folder/'n3-2b-reduction-differences.csv', deltas)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--folder', type=Path, default=Path('results-next'))
    parser.add_argument('--library', type=Path, required=True)
    parser.add_argument('--indices-only', action='store_true')
    parser.add_argument('--reductions-only', action='store_true')
    args = parser.parse_args()
    index_probe(args.library)
    if not args.indices_only:
        if not args.reductions_only:
            check(args.folder)
        check_reductions(args.folder)
