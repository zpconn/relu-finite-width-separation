"""Phase 1C variance reduction on the independent-width draws used by Phase 1E."""

import argparse
from pathlib import Path

import numpy as np

from refinement import COUNTS, WIDTHS
from static_ntk import estimate, geometry, statistics, write_rows


def static_rows():
    for m in WIDTHS:
        for seed in range(max(COUNTS.values())):
            ns = [n for n, count in COUNTS.items() if seed < count]
            rng = np.random.default_rng(np.random.SeedSequence([229731, seed, 1, m, 5]))
            acc = {}
            for start in range(0, m, 32768):
                p = rng.standard_normal((min(32768, m - start), 3))
                for n in ns:
                    block = statistics(p, geometry(n)[0])
                    acc[n] = [a + b for a, b in zip(acc[n], block)] if n in acc else block
            for n in ns:
                yield estimate(n, m, seed, acc[n])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    write_rows(p.parse_args().output, static_rows())
