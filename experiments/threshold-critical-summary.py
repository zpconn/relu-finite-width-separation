"""Compare critical width ratios with matched empirical kernels and isolated-face theory."""
import argparse
import csv
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.stats import t as student

from kernel_reference import coefficient
from kink_projection import projection


def records(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def interval(values):
    values=np.asarray(values,dtype=float)
    avg=values.mean()
    half=student.ppf(.975,len(values)-1)*values.std(ddof=1)/np.sqrt(len(values))
    return avg,avg-half,avg+half


def potential_multi(n,m):
    # Rayleigh radius and independent absolute standard-normal readout.
    def prob(t):
        v=np.sqrt(m)*np.sin(np.pi*t/(2*n))
        h=np.hypot(v,1)
        return 1/(h*(v+h))
    return quad(prob,1.,2.,epsabs=1e-13)[0]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input",default=Path("results/threshold-critical.csv"),type=Path)
    parser.add_argument("--refinement",default=Path("results/threshold-critical-refined.csv"),type=Path)
    parser.add_argument("--output",default=Path("results/threshold-critical-summary.csv"),type=Path)
    parser.add_argument("--layer",default=Path("results/threshold-critical-layer.csv"),type=Path)
    args=parser.parse_args()
    primary=records(args.input)
    controls={(int(r["n"]),int(r["m"]),int(r["seed"])):float(r["centered_shortfall_control"]) for r in records(args.layer)}
    fine={(int(r["n"]),int(r["ratio"]),int(r["seed"])):r for r in records(args.refinement)}
    with args.output.open("x",newline="") as out:
        w=None
        for n in sorted({int(r["n"]) for r in primary}):
            kappa=projection(n,2,"1+cos")[0]-projection(n,.5,"1+cos")[0]
            for ratio in sorted({int(r["ratio"]) for r in primary}):
                cell=[r for r in primary if int(r["n"])==n and int(r["ratio"])==ratio]
                val=lambda name: np.array([float(r[name]) for r in cell])
                m=n*n*ratio
                diff=[float(fine[n,ratio,int(r["seed"])]["controlled"])-float(r["controlled"])
                      for r in cell if (n,ratio,int(r["seed"])) in fine]
                row=dict(n=n,m=m,ratio=ratio,seeds=len(cell),c=coefficient(n,"relu"),
                         isolated_face=kappa/np.sqrt(m),isolated_face_large_grid=.539304308606/np.sqrt(ratio),
                         multi_tube_exact=potential_multi(n,m),max_rms=max(val("rms_slow").max(),val("rms_fast").max()),
                         min_static_rank=min(val("static_rank_slow").min(),val("static_rank_fast").min()),
                         refined_seeds=len(diff),mean_step_change=np.mean(diff) if diff else "",
                         max_abs_step_change=np.max(np.abs(diff)) if diff else "")
                for label in ("shortfall","controlled","static_controlled","dynamic","multi_tube",
                              "multi_net_slow","multi_net_fast","any_net_slow","any_net_fast"):
                    row[label],row[label+"_lo"],row[label+"_hi"]=interval(val(label))
                score=np.array([controls[n,m,int(r["seed"])] for r in cell])
                row["layer_controlled"],row["layer_lo"],row["layer_hi"]=interval(val("controlled")-score)
                if w is None:
                    w=csv.DictWriter(out,fieldnames=row)
                    w.writeheader()
                w.writerow(row)


if __name__=="__main__":
    main()
