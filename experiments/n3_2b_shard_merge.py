"""Install a complete ordered table while retaining the live original producer."""
import argparse
import csv
import os
import tempfile
from contextlib import suppress
from itertools import product
from pathlib import Path

from n3_2b_check import RATES, WIDTHS, endpoints


def read(path):
    with path.open() as fp:
        reader = csv.DictReader(fp)
        rows = {}
        for row in reader:
            key = int(row['seed']), int(row['m']), float(row['tau'])
            if key in rows or None in row.values():
                raise ValueError(f'{path} contains an incomplete or duplicate row at {key}')
            rows[key] = row
    return rows


def main(primary, tail, live, denominator, cutoff, end):
    endpoints(tail, WIDTHS, range(cutoff, end+1), denominator)
    before, after = read(primary), read(tail)
    if set(before) - set(product(range(196, end+1), WIDTHS, RATES)):
        raise ValueError('Original producer returned a record outside the registered cohort')
    for key in before.keys() & after.keys():
        if before[key] != after[key]:
            raise ValueError(f'Discrepancy between duplicate production records at {key}')
    merged = {k: row for k, row in before.items() if k[0] < cutoff}
    merged.update(after)
    if len(merged) != (end-195)*6:
        raise ValueError('The registered width/rate/seed grid is incomplete')
    with tempfile.NamedTemporaryFile(mode='w', dir=primary.parent, delete=False, newline='') as out:
        temp = Path(out.name)
        writer = csv.DictWriter(out, fieldnames=next(iter(merged.values())))
        writer.writeheader()
        writer.writerows(merged[k] for k in sorted(merged))
    try:
        endpoints(temp, WIDTHS, range(196, end+1), denominator)
        # The original pool may still be appending to its descriptor; keep that
        # inode available for an exact duplicate replay comparison after it ends.
        os.link(primary, live)
        os.replace(temp, primary)
    finally:
        with suppress(FileNotFoundError):
            temp.unlink()
    print(f'Installed {len(merged)} rows with {len(before.keys() & after.keys())} identical overlapping rows')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('primary', type=Path)
    parser.add_argument('tail', type=Path)
    parser.add_argument('live', type=Path)
    parser.add_argument('denominator', type=int)
    parser.add_argument('cutoff', type=int)
    parser.add_argument('end', type=int)
    a = parser.parse_args()
    main(a.primary, a.tail, a.live, a.denominator, a.cutoff, a.end)
