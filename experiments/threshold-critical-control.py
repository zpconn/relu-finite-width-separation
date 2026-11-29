"""Centered one-face control for the fixed-ratio experiment, evaluated on the same seeds."""
import argparse
import csv
from pathlib import Path
import numpy as np
from boundary_transport_precision import expectation, microscopic_control

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path,default=Path("results/threshold-critical-layer.csv"))
    args=p.parse_args()
    with args.output.open("x",newline="") as out:
        w=csv.writer(out)
        w.writerow(("n","m","ratio","seed","flux_slow","flux_fast","center_slow","center_fast","centered_shortfall_control"))
        for n in (5,7,9,11,15,19,21):
            angles=2*np.pi*np.arange(n)/n
            x=np.column_stack([np.cos(angles),np.sin(angles)])
            for ratio in (2,8,32):
                m=ratio*n*n
                cslow,cfast=[expectation(n,m,tau,"1+cos") for tau in (.5,2.)]
                for seed in range(32):
                    rng=np.random.default_rng(np.random.SeedSequence([229731,seed,0]))
                    half=rng.standard_normal((m//2,3))
                    slow,fast=[microscopic_control(x,half,tau,"1+cos") for tau in (.5,2.)]
                    score=((fast-cfast)-(slow-cslow))/np.sqrt(m)
                    w.writerow((n,m,ratio,seed,slow,fast,cslow,cfast,score))
                out.flush()

if __name__=="__main__":
    main()
