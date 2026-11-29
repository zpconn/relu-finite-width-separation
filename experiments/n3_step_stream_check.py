"""Independent raw-array reference for streaming moments, offset draws and both snapshots' endpoints."""
import argparse
import csv
from pathlib import Path

import numpy as np
import n3_step
import n3_step_stream as stream
from boundary_transport_precision import accumulated_grams, expectation, microscopic_control, static_controls


def main(native,output):
    n3_step.setup(native);stream.setup(native)
    configs=[(131072,0,257,['1+cos','constant']),
             (131206,1111,1009,['1+cos','constant']),
             (2**23,0,50003,['1+cos'])]
    with output.open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['m','offset','chunk','target','tau','mean_error','radial_error','shell_error',
                         'linear_error','quadratic_error','flux_error','adjusted_error'])
        for m,offset,chunk,targets in configs:
            seed=24;h=1/64
            observed=stream.one_seed((m,seed,h,targets,chunk,1e-10,offset))
            x,unused=n3_step.initial(2,seed)
            half=stream.generator(seed).standard_normal((offset+m//2,3))[offset:]
            gs=accumulated_grams(x,half)
            for row in observed:
                target,tau=row['target'],row['tau']
                y=1+x[:,0] if target=='1+cos' else np.ones(3)
                state=n3_step.integrate(x,half,y,tau,h)[-1]
                b,c1,c2=static_controls(3,tau,y,gs)
                flux=microscopic_control(x,half,tau,target)
                adj=np.sqrt(m)*(9*(state[2]-b*y.mean())-c1-c2)-flux+expectation(3,m,tau,target)
                err=[abs(state[2]-row['Y']),abs(np.sum(state[6:])-row['radial']),
                     max(abs(state[6+i]-row[f'radial_{i}']) for i in range(12)),
                     abs(c1-row['linear_control']),abs(c2-row['quadratic_control']),
                     abs(flux-row['flux']),abs(adj-row['adjusted'])]
                if max(err)>1e-8:raise ArithmeticError(err)
                writer.writerow([m,offset,chunk,target,tau,*err])
            del half,gs


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args();main(args.library,args.output)
