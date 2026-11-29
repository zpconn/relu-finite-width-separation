"""Match independently evolved continuum endpoints to the face coefficients."""
import csv
from pathlib import Path


RESULTS = Path(__file__).resolve().parent / 'results'
COHORTS = {
    'nonlinear-constant': 150,
    'nonlinear-constant-fine': 60,
    'nonlinear-coupled-constant': 2,
    'nonlinear-cos-pilot': 6,
    'nonlinear-cos-refined': 2,
    'nonlinear-cos-space': 2,
    'nonlinear-cos-time': 2,
    'nonlinear-cos-epsilon': 4,
    'nonlinear-cos-cutoff': 2,
    'nonlinear-cos-angular': 2,
    'nonlinear-cos-fine': 4,
    'nonlinear-cos-grid-pilot': 8,
    'nonlinear-cos-grid-refined': 8,
}


def read(stem):
    with (RESULTS / f'{stem}.csv').open() as stream:
        return list(csv.DictReader(stream))


def main():
    theory = {(int(row['n']), float(row['tau']), row['target']):
              float(row['constant_formula'] or row['single']) for row in read('kink_projection')}
    out = []
    for cohort, expected in COHORTS.items():
        raw = read(cohort)
        if len(raw) != expected:
            raise ValueError(f'{cohort} has {len(raw)} records, expected {expected}')
        grouped = {}
        for row in raw:
            rule = int(row.get('order', 0))
            target = '1+cos' if row.get('target') == 'cos' else 'constant'
            key = int(row['n']), target, float(row['epsilon']), rule
            rate = float(row['tau'])
            rates = grouped.setdefault(key, {})
            if rate in rates:
                raise ValueError(f'duplicate rate in {cohort}, {key}')
            rates[rate] = float(row['scaled_shift'])
        for (n, target, epsilon, rule), rates in sorted(grouped.items()):
            if set(rates) != {.5, 2.}:
                raise ValueError(f'missing matched rate in {cohort}')
            slow_ref, fast_ref = (theory[n, rate, target] for rate in (.5, 2.))
            pair = rates[2.] - rates[.5]
            pair_ref = fast_ref - slow_ref
            out.append(dict(cohort=cohort, n=n, target=target, epsilon=epsilon,
                            constant_order=rule or '', slow=rates[.5], fast=rates[2.],
                            paired=pair, slow_reference=slow_ref, fast_reference=fast_ref,
                            paired_reference=pair_ref, paired_gap=pair-pair_ref,
                            paired_gap_ppm=1e6*(pair-pair_ref)/pair_ref))
    with (RESULTS / 'nonlinear-continuum-summary.csv').open('w', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=out[0])
        writer.writeheader()
        writer.writerows(out)


if __name__ == '__main__':
    main()
