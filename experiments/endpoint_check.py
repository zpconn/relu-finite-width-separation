"""Compute the population finite-H slope and slowest kernel time scale."""
import csv
import math
import sys

import numpy as np

from kernel_reference import ACTIVATIONS, coefficient, gram, weight


def main():
    out = csv.writer(sys.stdout)
    out.writerow(("activation", "param", "N", "H", "c_infinite", "c_H_minus_c_infinite",
                  "min_eigen_slow", "min_eigen_fast", "slow_mode_fraction_slow",
                  "slow_mode_fraction_fast"))
    for activation, param in ACTIVATIONS:
        for n in (3, 5, 7):
            h = math.ceil(2*np.pi**2 * n**2 * np.log(2*np.sqrt(12)*n**3.5))
            minima, remaining, mean_tail = [], [], []
            for tau in (0.5, 2.0):
                k = gram(n, tau, activation, param) / n
                lam_min = np.linalg.eigvalsh(k)[0]
                minima.append(lam_min)
                remaining.append(np.exp(-h * lam_min))
                mean_tail.append(weight(n, tau, activation, param)*np.exp(-h*k[0].sum()))
            out.writerow([activation, param, n, h, coefficient(n, activation, param),
                          n*n*(mean_tail[1]-mean_tail[0]), *minima, *remaining])


if __name__ == "__main__":
    main()
