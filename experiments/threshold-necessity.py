"""Evaluate the candidate critical-circle phase functional. It prescribes the residual."""
import argparse
import csv
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre
from scipy.stats import qmc


def tilted_phase_integral(length, p):
    """Integral of t^(p-1) H(length*t), H(x)={x}(1-{x})/2, on [0,1]."""
    j=length.astype(int)
    frac=length-j
    nodes,weights=roots_legendre(12)
    nodes=(nodes+1)/2
    weights=weights/2
    high=int(j.max())
    cumul=np.zeros(high+1)
    if high:
        cumul[1]=.5*(1/(p+1)-1/(p+2))
        js=np.arange(1,high)
        cumul[2:]=cumul[1]+np.cumsum(((js[:,None]+nodes)**(p-1))@(weights*nodes*(1-nodes)/2))
    # Normalize before summing at j=0 to avoid zero denominators.
    value=.5*(length/(p+1)-length*length/(p+2))
    used=j>0
    v=frac[used,None]*nodes
    tail=(frac[used]/2)*np.sum(weights*(j[used,None]+v)**(p-1)*v*(1-v),axis=1)
    value[used]=(cumul[j[used]]+tail)/length[used]**p
    return value


def reduced(ratio,tau,marks):
    # a² tilts the absolute z-direction cosine of a standard 3D Gaussian from
    # a uniform law to density 3z². Azimuth and radial distance stay independent.
    z=marks[:,0]**(1/3)
    sinphi=np.sin(np.pi*marks[:,1]/2)
    u=z/np.sqrt((1-z)*(1+z))*sinphi
    l0=(2+tau)/np.pi**2
    l1=(1+tau)/8
    length=tau*u/(4*np.pi*l1*np.sqrt(ratio))
    return (tau/l1)*np.mean(tilted_phase_integral(length,l0/l1))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--power",type=int,default=15)
    p.add_argument("--replicates",type=int,default=12)
    p.add_argument("--output",type=Path,default=Path("results-next/threshold-necessity.csv"))
    a=p.parse_args()
    with a.output.open("x",newline="") as out:
        w=csv.writer(out)
        w.writerow(("ratio","slow","fast","paired","qmc_se","resolved_face","samples_per_scramble","scrambles"))
        for c in (.01,.1,.5,2,8,32,128,1024,65536):
            cases=[]
            for j in range(a.replicates):
                marks=qmc.Sobol(2,scramble=True,seed=71227+j).random_base2(a.power)
                cases.append([reduced(c,tau,marks) for tau in (.5,2.)])
            slow,fast=np.array(cases).T
            d=fast-slow
            w.writerow((c,slow.mean(),fast.mean(),d.mean(),d.std(ddof=1)/np.sqrt(len(d)),
                        .539304308606/np.sqrt(c),2**a.power,a.replicates))

if __name__=="__main__":
    main()
