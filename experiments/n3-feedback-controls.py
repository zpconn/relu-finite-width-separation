"""Centered projected initial Gram features for existing matched N=3 accuracy cohorts."""
import argparse
import csv
import ctypes
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from kernel_reference import gram

NAMES=("rf00","rf01","rf11","hh00","hh01","hh11","qr0","qr1","qh0","qh1")
WIDTHS=(2**17,2**19,2**21,2**23,2**25)
PAIR=(2**23,2**25)


def moments():
    x=np.array([1.,-.5,-.5])
    V=np.column_stack([np.ones(3),np.sqrt(2)*x])
    rf=gram(3,0.,"relu")
    hh=gram(3,1.,"relu")-rf
    matrices=[V.T@g@V/9 for g in (rf,hh)]
    return np.r_[*[mat[np.triu_indices(2)] for mat in matrices], 2/np.pi**2,0,1/np.pi**2,0]


def setup(lib):
    global accumulate
    arr=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
    accumulate=ctypes.CDLL(str(lib.resolve())).gram_sums
    accumulate.argtypes=[arr,ctypes.c_int,arr]
    accumulate.restype=None


def validate(library):
    setup(library)
    bank = np.random.default_rng(7352).standard_normal((99, 3))
    a, w = bank[:, 0], bank[:, 1:]
    theta = 2*np.pi*np.arange(3)/3
    x = np.column_stack((np.cos(theta), np.sin(theta)))
    V = np.column_stack((np.ones(3), np.sqrt(2)*x[:, 0]))
    scores = w@x.T
    h = np.maximum(0, scores)@V/3
    g = np.einsum("a,ai,ij,ik->ajk", a, scores>0, V, x)/3
    rf = h.T@h
    hh = np.einsum("aik,ajk->ij", g, g)
    radius = np.linalg.norm(w, axis=1)
    expected = np.r_[rf[np.triu_indices(2)], hh[np.triu_indices(2)],
                     (radius/np.pi)@h, (a*a/(np.pi*radius))@h]
    obtained = np.zeros(10)
    accumulate(bank, len(bank), obtained)
    np.testing.assert_allclose(obtained, expected, atol=2e-13, rtol=1e-13)


def seed_features(seed):
    rng=np.random.default_rng(np.random.SeedSequence([229731,seed,0]))
    sums=np.zeros(10)
    result=[]
    pos=0
    mu=moments()
    for m in WIDTHS:
        while pos < m//2:
            take=min(131072,m//2-pos)
            bank=rng.standard_normal((take,3))
            accumulate(bank,take,sums)
            pos+=take
        result.append(dict(m=m,seed=seed,**dict(zip(NAMES,sums/pos-mu))))
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library",type=Path,required=True)
    p.add_argument("--workers",type=int,default=2)
    p.add_argument("--output",type=Path,default=Path("results-next/n3-feedback-controls-moments.csv"))
    p.add_argument("--check", action="store_true", help="check the ten moments against direct NumPy sums and exit")
    a=p.parse_args()
    validate(a.library)
    if a.check:
        return
    with a.output.open("x",newline="") as out,ProcessPoolExecutor(a.workers,initializer=setup,initargs=(a.library,)) as pool:
        w=csv.DictWriter(out,fieldnames=("m","seed",*NAMES))
        w.writeheader()
        for block in pool.map(seed_features,range(24,132)):
            w.writerows(block)
            out.flush()


if __name__=="__main__":
    main()
