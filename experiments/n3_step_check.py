"""Compare full parameters and population observables against the released solver."""
import argparse
import csv
import ctypes
from pathlib import Path
import numpy as np
import antisymmetric as reference
import n3_step


def check(native,old,out):
    n3_step.setup(native)
    reference.setup(old)
    with out.open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['m','step','tau','target','steps','max_parameter_error','mean_error','radial_error','shell_error'])
        for m in [512,8192,131072]:
            x,half=n3_step.initial(m,24)
            orig=np.repeat(half,2,axis=0);orig[1::2,0]*=-1
            r0=np.linalg.norm(orig[:,1:],axis=1)
            bins=np.clip(np.floor(np.log2(r0)).astype(int)+10,0,11)
            for step,tau in [(1/4,.5),(1/8,2.)]:
                for target in n3_step.FAMILIES:
                    y=1+x[:,0] if target=='1+cos' else np.ones(3)
                    q=orig.copy();p=orig.copy();cap=200
                    assert reference.FLOW(3,m,q,x,y,tau,step,cap,0.,None)==cap
                    ss=n3_step.integrate(x,half,y,tau,step,steps=cap,coordinates=p)[-1]
                    r=np.linalg.norm(q[:,1:],axis=1)
                    div=np.pi*np.sqrt(m)
                    sag=q[:,0]*(r-np.einsum('ij,ij->i',q[:,1:],orig[:,1:])/r0)
                    direct=np.bincount(bins,weights=sag,minlength=12)/div
                    errors=[np.max(abs(p-q)),abs(ss[2]-q[:,0]@r/div),
                            abs(sum(ss[6:])-sum(direct)),np.max(abs(ss[6:]-direct))]
                    if max(errors)>4e-12:raise AssertionError(errors)
                    writer.writerow([m,step,tau,target,cap,*errors])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--library',required=True,type=Path)
    p.add_argument('--reference',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    a=p.parse_args();check(a.library,a.reference,a.output)
