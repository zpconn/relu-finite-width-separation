"""Experiment 1C. Exact empirical ReLU kernel interpolation and regression bias."""

import argparse
import csv
from pathlib import Path
from functools import lru_cache

import numpy as np

WIDTHS = (512, 2048, 8192, 32768, 131072, 524288)
COUNTS = {3: 200, 5: 128, 7: 96}
RATES = (0.5, 2.0)


@lru_cache
def geometry(n):
    angles = np.arange(n) * 2 * np.pi / n
    x = np.column_stack([np.cos(angles), np.sin(angles)])
    cos = x @ x.T
    cross = np.outer(x[:, 0], x[:, 1])
    theta = np.arctan2(abs(cross - cross.T), cos)
    gates = (np.pi - theta) / (2 * np.pi)
    cov = np.sin(theta) / (2 * np.pi) + gates * cos
    q = np.full(n, 1 / n)
    weight = []
    inverse = []
    for tau in RATES:
        k = cov + tau * gates * cos
        # Population row is constant by rotation invariance.
        inverse.append(np.linalg.inv(k))
        weight.append(np.linalg.solve(k, np.full(n, (2 + tau) / np.pi**2)))
    c = n**2 * (sum(weight[0]) - sum(weight[1]))
    return x, cos, cov, q, weight, inverse, c


def statistics(v, x):
    """Additive sample sums. Leading slots hold empirical matrices and rows."""
    a, w = v[:, 0], v[:, 1:]
    radius = np.linalg.norm(w, axis=1)
    z = w @ x.T
    h = np.maximum(z, 0.)
    gate_a = (z > 0) * a[:, None]
    # The continuous circle mean of ReLU(w.x) equals ||w|| / pi.
    pop_readout = (radius @ h) / np.pi
    pop_hidden = (np.divide(a*a, radius, out=np.zeros_like(a), where=radius>0) @ h) / np.pi
    ah = a[:, None] * h
    return [h.T @ h, gate_a.T @ gate_a, pop_readout, pop_hidden,
            ah.T @ ah, ah.sum(axis=0), np.dot(radius, a) / np.pi]


def estimate(n, m, seed, acc, quadratic=False):
    x, cos, cov, q, weight, inverse, c = geometry(n)
    h, gates, qa, qw, cov_sign, f, q0 = [v / m for v in acc]
    f, q0 = np.sqrt(m) * f, np.sqrt(m) * q0
    y = 1 + x[:, 0]
    delta = y - f
    x_deficit = 1 - q @ f
    z, drift, linear, second = [], [], [], []
    for j, tau in enumerate(RATES):
        k = h + tau * gates * cos
        qt = qa + tau * qw
        if np.linalg.eigvalsh(k)[0] <= 0:
            raise ValueError(f"singular empirical kernel at {(n,m,seed,tau)}")
        v = qt - weight[j] @ k
        diff = np.linalg.solve(k, v)
        drift.append(diff)
        linear.append(v @ inverse[j])
        if quadratic:
            p2 = -linear[-1] @ (k @ inverse[j] - np.eye(n))
            second.append(linear[-1] @ ((cov_sign - cov) @ q) + p2 @ (y + cov @ q))
        z.append(q0 + (weight[j] + diff) @ delta)
    d = n**2 * (z[0] - z[1])
    # E_sign[X(y-f)] given all w and |a|.
    cond_y = y + cov_sign @ q
    cond_score = -n**2 * (drift[0] - drift[1]) @ cond_y
    # The first-order score has exactly zero expectation.
    lin_score = -n**2 * (linear[0] - linear[1]) @ (y + cov @ q)
    ex2 = 1 + q @ cov @ q
    if quadratic:
        # Subtract the centered quadratic polynomial. Its exact expectation equals
        # the population Taylor coefficient times EX2 / m for every width.
        second_score = -n**2 * (second[0] - second[1])
        return dict(n=n, m=m, seed=seed, quadratic_score=second_score,
                    quadratic_adjusted=cond_score-lin_score-second_score+prefactor_cached(n)*ex2/m)
    return dict(n=n, m=m, seed=seed, X=x_deficit, D=d, c=c, q0=q0,
                Z_slow=z[0], Z_fast=z[1], raw_score=x_deficit*(c*x_deficit-d),
                conditional_score=cond_score, linear_score=lin_score,
                controlled_score=cond_score-lin_score, EX2=1 + q @ cov @ q)


def seed_rows(seed, widths=WIDTHS, ns=(3,5,7), block=32768, quadratic=False):
    rng = np.random.default_rng(np.random.SeedSequence([229731, seed, 0]))
    acc = {}
    previous = 0
    for m in widths:
        for start in range(previous, m, block):
            draw = rng.standard_normal((min(m-start, block), 3))
            for n in ns:
                stats = statistics(draw, geometry(n)[0])
                acc[n] = stats if n not in acc else [a+b for a,b in zip(acc[n], stats)]
        for n in ns:
            yield estimate(n, m, seed, acc[n], quadratic)
        previous = m


def prefactor(n, order=24):
    """Second-order Taylor coefficient at population moments, angular quadrature."""
    from numpy.polynomial.hermite import hermgauss
    from numpy.polynomial.laguerre import laggauss
    from numpy.polynomial.legendre import leggauss

    x, cos, cov, q, weight, inverse, _ = geometry(n)
    y = 1 + x[:, 0]
    u, uw = leggauss(order)
    rr, rw = laggauss(3)                  # ||w||^2 / 2 ~ Exp(1)
    aa, aw = hermgauss(4)                 # a / sqrt(2) has weight exp(-a^2)
    boundaries = (np.arange(n) * 2*np.pi/n + np.pi/2)
    edges = np.sort(np.r_[0., 2*np.pi, boundaries % (2*np.pi),
                          (boundaries+np.pi) % (2*np.pi)])
    coefficient = np.zeros(2)
    for lo, hi in zip(edges[:-1], edges[1:]):
        for node, quad in zip(u, uw):
            theta = (lo+hi)/2 + (hi-lo)*node/2
            unit = x @ [np.cos(theta), np.sin(theta)]
            pos = np.maximum(unit, 0.)
            gram_a = np.outer(pos, pos)
            gram_w = np.outer(1.*(unit>0), unit>0) * cos
            ptheta = (hi-lo) * quad / (4*np.pi)
            for radius2, pr in zip(2*rr, rw):
                for a2, pa in zip(2*aa**2, aw/np.sqrt(np.pi)):
                    c_one = a2 * radius2 * gram_a
                    for j,tau in enumerate(RATES):
                        k_one = radius2 * gram_a + tau*a2 * gram_w
                        q_one = (radius2 + tau*a2)*pos/np.pi
                        b1 = (q_one - weight[j] @ k_one) @ inverse[j]
                        # E[b1] = 0, so constant additive pieces may be dropped.
                        correction = b1 @ (c_one @ q - k_one @ inverse[j] @ (y + cov @ q))
                        coefficient[j] += pr * pa * ptheta * correction
    return n**2 * (coefficient[1] - coefficient[0]) / (1 + q @ cov @ q)


def summarize(rows, path):
    groups = {}
    for row in rows:
        groups.setdefault((row['n'], row['m']), []).append(row)
    results = []
    for (n, m), group in sorted(groups.items()):
        def col(name):
            return np.asarray([r[name] for r in group])
        x2, raw, controlled, ex2 = col('X')**2, col('raw_score'), col('controlled_score'), group[0]['EX2']
        nseed = len(group)
        indices = np.random.default_rng(723492).integers(nseed, size=(4096, nseed))
        br = raw[indices].mean(axis=1) / x2[indices].mean(axis=1)
        bc = controlled[indices].mean(axis=1) / ex2
        lo, hi = np.quantile(bc, [.025, .975])
        rlo, rhi = np.quantile(br, [.025,.975])
        results.append(dict(n=n, m=m, seeds=nseed, raw_shortfall=raw.mean()/x2.mean(),
                            raw_lo=rlo, raw_hi=rhi, controlled_shortfall=controlled.mean()/ex2,
                            controlled_lo=lo, controlled_hi=hi, m_shortfall=m*controlled.mean()/ex2,
                            m_lo=m*lo, m_hi=m*hi, delta_prefactor=prefactor_cached(n)))
    write_rows(path, results)


prefactor_cached = lru_cache(prefactor)


def write_rows(path, records):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('w', newline='') as stream:
        for i, row in enumerate(records):
            if i == 0:
                writer = csv.DictWriter(stream, fieldnames=row)
                writer.writeheader()
            writer.writerow(row)
            stream.flush()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory', type=Path, default=Path('results/1c'))
    parser.add_argument('--quadratic', action='store_true', help='Write supplementary centered second-order control scores')
    args = parser.parse_args()
    def rows():
        for seed in range(max(COUNTS.values())):
            yield from seed_rows(seed, ns=[n for n in COUNTS if seed < COUNTS[n]], quadratic=args.quadratic)
    if args.quadratic:
        write_rows(args.directory/'quadratic.csv', rows())
        return
    raw_path = args.directory/'static.csv'
    write_rows(raw_path, rows())
    with raw_path.open() as stream:
        records = [{k:(int(v) if k in ('n','m','seed') else float(v))
                    for k,v in row.items()} for row in csv.DictReader(stream)]
    summarize(records, args.directory/'summary.csv')


if __name__ == '__main__':
    main()
