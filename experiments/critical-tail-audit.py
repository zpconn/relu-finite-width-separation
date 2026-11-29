"""Matched actual and prescribed alias, residual spectrum, and tangent-kernel continuation at critical widths."""
import argparse
import csv
import ctypes
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import numpy as np
from kernel_reference import coefficient, gram


def bind(path):
    global actual,prescribed
    lib=ctypes.CDLL(str(path.resolve()));vec=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
    iv=np.ctypeslib.ndpointer(dtype=np.int32,flags='C_CONTIGUOUS');I=ctypes.c_int;D=ctypes.c_double
    actual=lib.critical_actual;actual.argtypes=[I,I,vec,vec,vec,D,D,I,D,iv,I,vec,iv];actual.restype=I
    prescribed=lib.critical_prescribed;prescribed.argtypes=[I,I,vec,vec,D,D,D,D,iv,I,vec];prescribed.restype=I


def alias(p,n):
    # Exact orbit sum for each odd-grid unit ReLU, with stable folded subtraction.
    angle=np.arctan2(p[:,2],p[:,1]);delta=angle-np.floor(angle*n/np.pi+.5)*np.pi/n
    h=np.pi/(2*n);s=h/np.sin(h)
    folded=(n*n/np.pi)*(1-s+2*s*np.sin(delta/2)**2)
    return (p[:,0]*np.hypot(p[:,1],p[:,2]))@folded/np.sqrt(len(p))


def diagnostics(p,x,y,tau,terminal_residual):
    n=len(x);m=len(p);a=p[:,0];w=p[:,1:];z=w@x.T;g=z>0;h=np.maximum(z,0.)
    R=np.linalg.norm(w,axis=1);Y=a@R/(np.pi*np.sqrt(m));f=(a@h)/np.sqrt(m);r=f-y
    ali=alias(p,n);error=ali-n*n*(Y-f.mean());assert abs(error)<1e-9,(error,n,m)
    G=g*a[:,None];K=(h.T@h+(G.T@G)*(x@x.T)*tau)/m
    av_h=R/np.pi-h.mean(1);av_w=np.divide(w,R[:,None],out=np.zeros_like(w),where=R[:,None]>0)/np.pi-g@x/n
    row=n*n*(av_h@h+tau*((g.T@(a[:,None]**2*av_w))*x).sum(1))/m
    eig,U=np.linalg.eigh(K);mask=eig>max(eig[-1]*1e-12,1e-15)
    frozen=((row@U[:,mask])/eig[mask])@U[:,mask].T
    modes=np.fft.rfft(r);k=np.arange(len(modes))
    out=dict(Y=Y,alias=ali,grid_error_n2=n*n*r.mean(),rms=np.linalg.norm(r)/np.sqrt(n),
             alias_identity_error=error,gram_min=eig[0]/n,gram_rank=mask.sum(),
             frozen_terminal_adjustment=frozen@terminal_residual)
    for name,subset in [('target',k<=1),('even_high',(k>=2)&(k%2==0)),('odd_high',(k>=3)&(k%2==1))]:
        comp=np.fft.irfft(modes*subset,n=n)
        out[f'rms_{name}']=np.linalg.norm(comp)/np.sqrt(n)
        out[f'alias_rate_{name}']=-row@comp/n
        out[f'frozen_future_{name}']=-frozen@comp
    return out


def run(job):
    ref,step=job;n=int(ref['n']);m=int(ref['m']);seed=int(ref['seed']);cap=round(float(ref['H'])/step)
    angles=np.arange(n)*2*np.pi/n;x=np.column_stack([np.cos(angles),np.sin(angles)]);y=1+x[:,0]
    rng=np.random.default_rng(np.random.SeedSequence([229731,seed,0]));half=rng.standard_normal((m//2,3));p0=np.tile(half,(2,1));p0[m//2:,0]*=-1
    # Native block boundaries keep the inherited mask grouping exactly reproducible.
    steps=np.array([round(t/step) for t in (4,12,28,60,124,252)],dtype=np.int32)
    rows=[]
    for tau,label in ((.5,'slow'),(2.,'fast')):
        obs=np.full(len(steps)+1,-1,dtype=np.int32);states=np.zeros((len(obs),m,3))
        end=actual(n,m,p0,x,y,tau,step,cap,1e-9,steps,len(steps),states,obs)
        if step==.25:assert end==int(ref[f'updates_{label}']),(n,m,seed,tau,end,ref[f'updates_{label}'])
        l0,l1=np.fft.rfft(gram(n,tau,'relu')[0]/n)[:2].real
        selected=np.nonzero(obs>=0)[0];stops=np.minimum(obs[selected],round(256./step)).astype(np.int32)
        samples=np.empty((len(stops),m,3));got=prescribed(n,m,p0,x,tau,step,l0,l1,stops,len(stops),samples)
        assert got==stops[-1]
        terminal_p=states[-1];terminal_residual=terminal_p[:,0]@np.maximum(terminal_p[:,1:]@x.T,0.)/np.sqrt(m)-y
        for i,j in enumerate(selected):
            d=diagnostics(states[j],x,y,tau,terminal_residual);rep=abs(d['Y']-float(ref[f'Y_{label}'])) if j==len(steps) and step==.25 else None
            if rep is not None:assert rep<1e-9,(n,m,seed,tau,rep)
            tm=float(stops[i])*step;R2=(samples[i]**2).sum()/m
            B=np.exp(-tm*l0)/l0+np.exp(-tm*l1)/l1
            prescribed_tail=n*n*max(1,tau)*(1+1/np.pi)*R2*B*np.exp(2*max(1,tau)*B/np.sqrt(m)) if obs[j]>stops[i] else 0.
            rows.append(dict(n=n,m=m,ratio=int(ref['ratio']),seed=seed,tau=tau,h=step,stage='stop' if j==len(steps) else str(j),
                             time=float(obs[j])*step,H=ref['H'],prescribed_time=tm,alpha_limit=coefficient(n,'relu'),
                             prescribed_alias=alias(samples[i],n),prescribed_tail_bound=prescribed_tail,
                             replay_abs_difference=rep,**d))
    return rows


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--library',type=Path,required=True)
    p.add_argument('--grids',type=int,nargs='+',default=[5,7,9,11,15,19,21]);p.add_argument('--ratios',type=int,nargs='+',default=[2,8,32])
    p.add_argument('--seeds',type=int,default=32);p.add_argument('--workers',type=int,default=4);p.add_argument('--step',type=float,default=.25)
    p.add_argument('--output',type=Path,default=Path('results-next/critical-tail-audit.csv'));args=p.parse_args()
    with Path('results/threshold-critical.csv').open() as f:
        refs=[r for r in csv.DictReader(f) if int(r['seed'])<args.seeds and int(r['ratio']) in args.ratios and int(r['n']) in args.grids]
    with args.output.open('x',newline='') as out,ProcessPoolExecutor(args.workers,initializer=bind,initargs=(args.library,)) as pool:
        writer=None
        for rows in pool.map(run,[(r,args.step) for r in refs]):
            if writer is None:writer=csv.DictWriter(out,fieldnames=rows[0]);writer.writeheader()
            writer.writerows(rows);out.flush()
