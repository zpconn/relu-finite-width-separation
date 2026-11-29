"""Step-refine the discrete inward-contact statistic on a paired 1D subset."""
import argparse
import csv
from pathlib import Path

from antisymmetric import experiment, setup, TARGETS


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    setup(args.library)
    with args.output.open("x", newline="") as f:
        writer = None
        for seed in range(8):
            for n in (3,7,15):
                for target in TARGETS:
                    for step in (.25,.0625,.015625):
                        row, = experiment((n,8192,seed,target,[2.],step))
                        if writer is None:
                            writer = csv.DictWriter(f,fieldnames=row)
                            writer.writeheader()
                        writer.writerow(row)
                        f.flush()


if __name__ == "__main__":
    main()
