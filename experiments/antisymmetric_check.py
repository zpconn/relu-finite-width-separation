"""Independent dense-step check of the 1D parameter updates and gate accounting."""
import argparse
import ctypes
from pathlib import Path

import numpy as np
import antisymmetric as run


def direct(x, y, p0, tau, h, steps):
    p = p0.copy()
    n, m = len(x), len(p)
    ever, inward = (np.zeros((m,n), dtype=bool) for _ in range(2))

    def grad(v):
        z = v[:,1:] @ x.T
        g = z > 0
        hval = np.maximum(z,0)
        r = (y - (hval.T @ v[:,0]) / np.sqrt(m))/(n*np.sqrt(m))
        force = (g*r) @ x
        return np.column_stack((hval@r, tau*v[:,:1]*force)), g, r, force

    for _ in range(steps):
        k1, g, r, force = grad(p)
        k2, *_ = grad(p + h*k1)
        q = p + .5*h*(k1+k2)
        changed = g != (q[:,1:] @ x.T > 0)
        off = force @ x.T - g*r*np.einsum("ij,ij->i", x, x)
        on = off + r*np.einsum("ij,ij->i",x,x)
        inward |= changed & (p[:,:1]*off > 0) & (p[:,:1]*on < 0)
        ever |= changed
        p = q
    return p, (ever.sum(), inward.sum())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", required=True, type=Path)
    args = parser.parse_args()
    run.setup(args.library)
    worst = 0.
    totals = np.zeros(2, dtype=np.int64)
    for n in (3,7,15):
        for target in run.TARGETS:
            x, p = run.initial_data(n, 512, 7)
            y = np.ones(n) if target == "constant" else 1+x[:,0]
            for tau in (.25, 2., 4.):
                actual = p.copy()
                count = (ctypes.c_longlong*3)()
                assert run.FLOW(n, len(p), actual, x, y, tau, .125, 88, 0., count) == 88
                expected, counts = direct(x, y, p, tau, .125, 88)
                np.testing.assert_allclose(actual, expected, rtol=0., atol=3e-13)
                np.testing.assert_array_equal(count[:2], counts)
                assert count[2] == np.count_nonzero((actual[:,1:] @ x.T > 0) != (p[:,1:] @ x.T > 0))
                worst = max(worst, np.abs(actual-expected).max())
                totals += counts
    # At a stationary face the scalar dot can be exactly zero while a BLAS
    # dot on the same weights rounds positive. Exercise that production case.
    edge, = run.experiment((3, 8192, 4, "constant", [.5], .25))
    assert edge["final_flipped_faces"] <= edge["ever_flipped_faces"]
    print(f"18 endpoint and face-count comparisons; max parameter difference {worst:.3g}; "
          f"{totals[0]} crossed and {totals[1]} inward faces across runs")


if __name__ == "__main__":
    main()
