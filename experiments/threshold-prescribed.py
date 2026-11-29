"""Critical ratio diagnostic with exact grid sums and an externally prescribed residual."""
import argparse
import csv
from pathlib import Path
import numpy as np
from scipy.special import ndtri
from scipy.stats import qmc
from kernel_reference import gram



def drifts(n,p,tau,eps,A,B):
    a,wx,wy=p
    theta=np.arctan2(wy,wx)
    j=np.floor(theta*n/np.pi+.5).astype(int)
    psi=j*np.pi/n
    cs,sn=np.cos(psi),np.sin(psi)
    sign=1-2*((n//2+j)%2)
    loc=sign/(4*n)
    sec=1/np.cos(np.pi/n)
    M=A/(2*n*np.sin(np.pi/(2*n)))
    fx=M*cs+B*(.25+loc*(1-(cs*cs-sn*sn)*sec))
    fy=M*sn-B*loc*2*cs*sn*sec
    return eps*np.array([wx*fx+wy*fy,tau*a*fx,tau*a*fy])


def alias(n,theta):
    delta=theta-np.floor(theta*n/np.pi+.5)*np.pi/n
    h=np.pi/(2*n)
    return n*n/np.pi*(1-h/np.sin(h)+2*np.sin(delta/2)**2*(h/np.sin(h)))


def sample(n,c,tau,marks,step,T):
    # Integrate a readout-mirrored pair in exact prescribed grid fields.
    a0=ndtri(.5+.5*marks[:,0]);R=np.sqrt(-2*np.log1p(-marks[:,1]))
    phi=2*np.pi*marks[:,2]
    a=np.concatenate([a0,-a0]);r=np.tile(R,2);phi=np.tile(phi,2)
    p=np.array([a,r*np.cos(phi),r*np.sin(phi)])
    m=c*n*n
    eps=1/np.sqrt(m)
    l0,l1=np.fft.rfft(gram(n,tau,"relu")[0]/n)[:2].real
    times=np.arange(round(T/step)+1)*step
    As,Bs=np.exp(-l0*times),np.exp(-l1*times)
    for i in range(len(times)-1):
        k1=drifts(n,p,tau,eps,As[i],Bs[i])
        k2=drifts(n,p+step*k1,tau,eps,As[i+1],Bs[i+1])
        p+=.5*step*(k1+k2)
    actual=p[0]*np.hypot(p[1],p[2])*alias(n,np.arctan2(p[2],p[1]))
    moved=phi-eps*tau*(a/r)*np.sin(phi)*(-np.expm1(-l1*T))/(4*l1)
    # Exact zero after averaging the two branches and uniform orientation.
    centered=actual-a*r*alias(n,moved)
    return np.mean(centered)/eps


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,default=Path("results-next/threshold-prescribed.csv"))
    parser.add_argument("--power",type=int,default=11)
    parser.add_argument("--scrambles",type=int,default=8)
    parser.add_argument("--grids",type=int,nargs="+",default=[21,81,255])
    parser.add_argument("--step",type=float,default=.0625)
    parser.add_argument("--time",type=float,default=48.)
    opts=parser.parse_args()
    with opts.output.open("x",newline="") as out:
        w=csv.writer(out)
        w.writerow(("n","ratio","tau","time","step","scramble","point_pairs","quadrature_contrast"))
        for n in opts.grids:
            ratio=8
            for rep in range(opts.scrambles):
                marks=qmc.Sobol(3,scramble=True,seed=25847+rep).random_base2(opts.power)
                for tau in (.5,2.):
                    val=sample(n,ratio,tau,marks,opts.step,opts.time)
                    w.writerow((n,ratio,tau,opts.time,opts.step,rep,len(marks),val))
                    out.flush()


if __name__=="__main__":
    main()
