"""Deterministic mirrored smooth-flow diagnostic at a prescribed 1/sqrt(m) kick.

Quadrature masses represent a population. The parameter m sets the kick and
output normalization independently of node count. Compare to the frozen
interpolant evaluated on precisely the same quadrature.
"""
import argparse
import csv
import math
from pathlib import Path
import sys

import numpy as np
from scipy.special import roots_hermitenorm, roots_legendre
import torch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from activation_flow import etd4_step
from kernel_reference import radial_mean

RULES = {'coarse':(14,8,4), 'medium':(22,14,6), 'fine':(32,24,8), 'higher':(44,44,8), 'highest':(52,72,8)}
ACTS = [('softplus',2.),('softplus',5.),('gelu',0.)]

def rule(n, order):
    nr, rotations, na = RULES[order]
    # Conditional on |a|, use both readout signs on each hidden vector.
    a, aw = roots_hermitenorm(na)
    take = a>0
    a, aw = a[take], 2*aw[take]/math.sqrt(2*math.pi)
    u, rw = roots_legendre(nr)
    r = 5.5*(u+1)
    rw = 5.5*rw*r*np.exp(-r*r/2)
    angle=2*np.pi*np.arange(n*rotations)/(n*rotations)
    aa, rr, tt = np.meshgrid(a,r,angle,indexing='ij')
    weights = np.broadcast_to(aw[:,None,None]*rw[None,:,None]/len(angle), aa.shape).ravel().copy()
    # A Gaussian radial tail of exp(-121/2) is truncated.
    weights /= weights.sum()
    return aa.ravel(), (rr*np.cos(tt)).ravel(), (rr*np.sin(tt)).ravel(), weights


class QuadratureFlow:
    def __init__(self,n,m,tau,activation,param,order,device):
        self.n = n
        self.eps = m**-.5
        self.stau = math.sqrt(tau)
        self.activation, self.param = activation, param
        a,wx,wy,weights = rule(n,order)
        def tensor(v):
            return torch.as_tensor(v, dtype=torch.float64, device=device)
        self.a,self.wx,self.wy,self.weights = map(tensor,(a,wx,wy,weights))
        self.sqrtq=(self.weights/2).sqrt()
        u = 2*np.pi*np.arange(n)/n
        self.x,self.y=tensor(np.cos(u))[:,None],tensor(np.sin(u))[:,None]
        self.z0=self.x*self.wx+self.y*self.wy
        self.target=1+self.x[:,0]

    def rhs(self,p,jacobian=False):
        # Parameters are stored as sqrt(q_i)*(theta_i-theta_i(0))/eps,
        # where theta=(a,w/sqrt(tau)) and q_i is branch mass. This makes
        # the flow Euclidean gradient descent for the quadrature output.
        d = p.reshape(3,2,-1)/self.sqrtq
        da, dx, dy = d[0], self.stau*d[1], self.stau*d[2]
        dz=self.x[:,None,:]*dx+self.y[:,None,:]*dy
        z=self.z0[:,None,:]+self.eps*dz
        zplus,zminus=z[:,0],z[:,1]
        direction=dz[:,0]-dz[:,1]
        gap=self.eps*direction
        if self.activation=='softplus':
            beta=self.param
            val=torch.nn.functional.softplus(z,beta=beta,threshold=40)
            der=torch.sigmoid(beta*z)
            # log(1+exp(z+h))-log(1+exp(z)) by a relative increment.
            diff=torch.log1p(der[:,1]*torch.expm1(beta*gap))/(beta*self.eps)
        else:
            cdf=.5*torch.erfc(-z/math.sqrt(2))
            density=torch.exp(-z*z/2)/math.sqrt(2*math.pi)
            val=z*cdf
            der=cdf+z*density
            mid=(zplus+zminus)/2
            md=torch.exp(-mid*mid/2)/math.sqrt(2*math.pi)
            prime=.5*torch.erfc(-mid/math.sqrt(2))+mid*md
            third=md*mid*(mid*mid-4)
            fifth=md*mid*((mid*mid-11)*mid*mid+18)
            series=direction*(prime+gap**2*(third/24+gap**2*fifth/1920))
            diff=torch.where(abs(gap)<.025,series,(val[:,0]-val[:,1])/self.eps)
        # The exactly cancelling zeroth-order readouts have been eliminated.
        f=((val*da).sum(dim=1)+self.a*diff)@self.weights/2
        residual=f-self.target
        readouts=torch.stack((self.a,-self.a))+self.eps*da
        base=val*self.sqrtq
        dw=der*readouts*self.sqrtq*self.stau
        jac=torch.cat((base.flatten(1),(self.x[:,None]*dw).flatten(1),
                       (self.y[:,None]*dw).flatten(1)),dim=1)
        force=(-residual/self.n)@jac
        return (residual,force,jac) if jacobian else force

    def population(self,p):
        da,dx,dy=(p.reshape(3,2,-1)/self.sqrtq).cpu().numpy()
        a=self.a.cpu().numpy()
        dx,dy=self.stau*dx,self.stau*dy
        wx=self.wx.cpu().numpy()+self.eps*dx
        wy=self.wy.cpu().numpy()+self.eps*dy
        r=np.hypot(wx,wy)
        means,_=radial_mean(r,self.activation,self.param)
        # Stable difference of radii followed by the fundamental theorem
        # of calculus. The derivative is integrated over the short segment.
        dr=((dx[0]-dx[1])*wx.sum(axis=0)+(dy[0]-dy[1])*wy.sum(axis=0))/r.sum(axis=0)
        nodes,weights=roots_legendre(8)
        pos=(r[0]+r[1])/2 + nodes[:,None]*(self.eps*dr/2)
        _,slope=radial_mean(pos,self.activation,self.param)
        return np.dot((da*means).sum(axis=0)+a*dr*(weights@slope/2),self.weights.cpu().numpy())/2

    def popjac0(self):
        r=np.hypot(self.wx.cpu().numpy(),self.wy.cpu().numpy())
        v,d=radial_mean(r,self.activation,self.param)
        q=self.sqrtq.cpu().numpy()
        coef=self.stau*self.a.cpu().numpy()*d*q/r
        wx,wy=self.wx.cpu().numpy(),self.wy.cpu().numpy()
        return torch.as_tensor(np.concatenate((v*q,v*q,coef*wx,-coef*wx,coef*wy,-coef*wy)),device=self.a.device)

def run(n,m,tau,act,beta,order,h,device):
    net=QuadratureFlow(n,m,tau,act,beta,order,device)
    p=torch.zeros(6*len(net.a),dtype=torch.float64,device=device)
    residual,force,jac=net.rhs(p,True)
    weight=torch.linalg.solve(jac@jac.T, jac@net.popjac0())
    static=float(weight@net.target)
    elapsed=0.
    for i in range(1500):
        rms=float(residual.square().mean().sqrt())
        if rms<2e-12:
            break
        step=h*(1+elapsed)
        p=etd4_step(net,p,force,jac,step)
        elapsed+=step
        residual,force,jac=net.rhs(p,True)
    else:
        raise ValueError(f'integration failed at rms={rms} for {(n,m,tau,act,beta,order)}')
    mean=net.population(p)
    projected=mean-float(weight@residual)
    return dict(n=n,m=m,tau=tau,activation=act,param=beta,rule=order,step=h,pairs=len(net.a),
                steps=i,rms=rms,Y=mean,Z_static=static,residual_projection=mean-projected,
                scaled_motion=m*n*n*(projected-static))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--rules',nargs='+',default=['coarse','medium','fine'],choices=RULES)
    p.add_argument('--widths',type=int,nargs='+',default=[8192,32768,131072])
    p.add_argument('--grids',type=int,nargs='+',default=[3,5,7])
    p.add_argument('--step',type=float,default=.25)
    p.add_argument('--device',default='cpu')
    p.add_argument('--activation',nargs='+',default=['softplus,2','softplus,5','gelu,0'])
    args=p.parse_args()
    torch.set_num_threads(1)
    with args.output.open('w',newline='') as f:
        writer=None
        for name in args.rules:
            for activation in args.activation:
                act,b=activation.split(',')
                for n in args.grids:
                    for m in args.widths:
                        for tau in (.5,2.):
                            row=run(n,m,tau,act,float(b),name,args.step,args.device)
                            if writer is None:
                                writer=csv.DictWriter(f,fieldnames=row)
                                writer.writeheader()
                            writer.writerow(row)
                            f.flush()

if __name__=='__main__':
    main()
