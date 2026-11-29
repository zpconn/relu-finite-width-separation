"""Analytic moment, symmetry, spectral and independent endpoint checks."""
import csv
from pathlib import Path
import numpy as np

from boundary_transport import Interface, Velocity, coefficient, grid_kernel
from boundary_transport_multimode import multimode, zeros


def main():
    for u,s in [(-2.,.5),(.5,1.),(-.4,1.),(.4,-1.)]:
        face=Interface(Velocity(u,0.,1.),Velocity(s,0.,1.))
        for z in [.1,.5,.9]:
            d1,d2=face.defects(z)
            elapsed=1-z
            expected=elapsed*(abs(u)-abs(u+s))
            loss=0.
            if u*(u+s)<0:
                g=-u/s
                loss=elapsed*abs(s)*g*(1-g)
            np.testing.assert_allclose([d1,d2],[expected,expected-loss],atol=1e-14)
    expected_roots=[.2,.3,.7]
    coeff=np.polynomial.polynomial.polyfromroots(expected_roots)
    np.testing.assert_allclose(zeros(np.arange(4.),coeff),expected_roots,atol=1e-12)
    for n in [3,5,7,9,11,15]:
        angles,lam0,_=grid_kernel(n,1.)
        for tau in [.25,.5,1.,2.,4.]:
            _,lam0,_=grid_kernel(n,tau)
            b=(2+tau)/(np.pi**2*lam0)
            np.testing.assert_allclose(coefficient(n,tau,1,0,0)[0],
                                       tau**2*b/(8*np.pi*lam0**2),atol=1e-13)
        y=1+.3*np.cos(angles)-.7*np.sin(angles)
        value=coefficient(n,2.,1,.3,-.7)[0]
        np.testing.assert_allclose(multimode(np.roll(y,1),2.)[0],value,rtol=1e-8)
        np.testing.assert_allclose(multimode(-2*y,2.)[0],-4*value,rtol=1e-8)
    base=Path(__file__).resolve().parent/'results'
    with (base/'kink_projection.csv').open() as f:
        targets={(int(r['n']),float(r['tau']),r['target']):
                 (float(r['single']),float(r['repelling_stick'])) for r in csv.DictReader(f)}
    diffs=[]
    with (base/'boundary_transport.csv').open() as f:
        for r in csv.DictReader(f):
            key=(int(r['n']),float(r['tau']),r['target'])
            if key in targets and float(r['tolerance'])==1e-9:
                diffs.extend(abs(np.array([float(r['scaled_shift_coefficient']),
                             float(r['repelling_stick_coefficient'])])-targets[key]))
    assert len(diffs)==120 and max(diffs)<1e-8
    print(f"60 two-method comparisons including repelling continuations; max difference {max(diffs):.3g}")


if __name__=="__main__":
    main()
