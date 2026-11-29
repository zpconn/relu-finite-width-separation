"""Analytic hit time and interior-root checks for the clamped event integrator."""
import numpy as np
from scipy.integrate import quad

from antisymmetric_sliding import first_quadratic_exit, polynomial_exits, trace


def main():
    # Two interior zeros with matching positive endpoint signs.
    c=np.array([.08])
    l=np.array([-.6])
    q=np.array([1.])
    np.testing.assert_allclose(first_quadratic_exit(c,l,q),[.2],atol=1e-14)
    poly=np.polynomial.polynomial.polyfromroots([.15,.21,.66,.78])
    np.testing.assert_allclose(polynomial_exits(poly[None,:]),[.15],atol=1e-12)

    # One neuron, one node, tau=1. While w_x>0, a²-w_x² is conserved.
    # At w_x=0, selecting g=0 pins the neuron and leaves the other coordinate fixed.
    x=np.array([[1.,0.]])
    p=np.array([[-1.,.25,.5]])
    y=np.ones(1)
    C=p[0,0]**2-p[0,1]**2
    hit=quad(lambda z: 1/(np.sqrt(C+z*z)*(1+z*np.sqrt(C+z*z))),0,p[0,1])[0]
    end=-np.sqrt(C)*abs(p[0,2])/np.pi
    errors=[]
    for h in [.125,.0625,.03125,.015625]:
        result=trace(x,p,y,1.,h,1.)
        assert result['distinct_contact_faces']==1
        assert result['arrivals']==1 and result['releases']==0
        errors.append((abs(result['contact_time']-(1-hit)),abs(result['clamped_Y']-end)))
    errors=np.array(errors)
    assert np.all(errors[1:] < .4*errors[:-1])
    assert errors[-1,0] < 3e-5 and errors[-1,1] < 5e-6
    print(f"exact hit {hit:.10f}, occupation {1-hit:.10f}, mean {end:.10f}; "
          f"finest errors {errors[-1]}")


if __name__=='__main__':
    main()
