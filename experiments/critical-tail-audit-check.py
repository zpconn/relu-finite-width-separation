"""Verify prescribed sector flow against direct grid forcing and the frozen alias projection by least squares."""
import argparse
import importlib.util
from pathlib import Path
import numpy as np
from kernel_reference import gram


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--library',type=Path,required=True)
    a=parser.parse_args();spec=importlib.util.spec_from_file_location('critical_tail',Path(__file__).with_name('critical-tail-audit.py'))
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);module.bind(a.library)
    for n in (5,11,21):
        m=2*n*n;th=np.arange(n)*2*np.pi/n;x=np.column_stack([np.cos(th),np.sin(th)]);y=1+x[:,0]
        draws=np.random.default_rng(37).normal(size=(m//2,3));p=np.tile(draws,(2,1));p[m//2:,0]*=-1
        for tau in (.5,2.):
            l0,l1=np.fft.rfft(gram(n,tau,'relu')[0]/n)[:2].real
            times=np.array([16],dtype=np.int32);state=np.zeros((1,m,3));h=.25
            assert module.prescribed(n,m,p,x,tau,h,l0,l1,times,1,state)==times[0]
            def direct(at,t):
                gates=at[:,1:]@x.T>0;field=gates@((np.exp(-l0*t)+np.exp(-l1*t)*x[:,0])[:,None]*x)/(n*np.sqrt(m))
                return np.column_stack([(field*at[:,1:]).sum(1),tau*at[:,0,None]*field])
            exact=p.copy()
            for i in range(times[0]):
                v=direct(exact,i*h);exact+=h/2*(v+direct(exact+h*v,(i+1)*h))
            np.testing.assert_allclose(exact,state[0],rtol=0,atol=2e-14)
            # The minimum-metric parameter update that interpolates the current residual gives
            # a direct parameter-space check of the alias derivative and its kernel representation.
            r=np.linalg.norm(exact[:,1:],axis=1);z=exact[:,1:]@x.T;g=z>0;hr=np.maximum(z,0.)
            J=np.stack([hr,np.sqrt(tau)*exact[:,0,None]*g*x[:,0],np.sqrt(tau)*exact[:,0,None]*g*x[:,1]],axis=1).reshape(-1,n).T/np.sqrt(m)
            jq=np.column_stack([r/np.pi,np.sqrt(tau)*exact[:,0,None]*exact[:,1:]/(np.pi*r[:,None])]).ravel()/np.sqrt(m)
            terminal=np.zeros(n);d=module.diagnostics(exact,x,y,tau,terminal)
            deficit=y-exact[:,0]@hr/np.sqrt(m);v=np.linalg.lstsq(J,deficit,rcond=None)[0]
            ref=n*n*(jq-J.mean(0))@v
            np.testing.assert_allclose(ref,sum(d['frozen_future_'+k] for k in ('target','even_high','odd_high')),rtol=1e-10,atol=2e-10)
    print('Six prescribed-sector and six frozen-projection comparisons passed.')


if __name__=='__main__':main()
