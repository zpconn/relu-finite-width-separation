"""Aggregate 1D raw runs with shared-seed uncertainty for exponents and contrasts."""
import argparse
import csv
import math
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.stats import t
from antisymmetric import WIDTHS, TAUS, GRIDS, TARGETS


def mean_se_ci(v):
    v = np.array(v)
    mean = v.mean()
    se = v.std(ddof=1)/math.sqrt(len(v))
    d = t.ppf(.975,len(v)-1)*se
    return dict(mean=mean,se=se,lo=mean-d,hi=mean+d)


def analyze(path, output, seeds, control_file):
    controls = {}
    with control_file.open() as f:
        for r in csv.DictReader(f):
            key = (int(r["n"]),int(r["m"]),int(r["seed"]),float(r["tau"]),r["target"])
            if key in controls: raise ValueError(f"duplicate control {key}")
            controls[key] = float(r["scaled_control"])
    cells = defaultdict(dict)
    pairs = defaultdict(dict)
    with path.open() as stream:
        for row in csv.DictReader(stream):
            n, m, s = (int(row[k]) for k in ("n","m","seed"))
            tau, target = float(row["tau"]), row["target"]
            stats = dict(shift=float(row["scaled_shift"]), motion=float(row["scaled_motion"]))
            stats["static"] = stats["shift"] - stats["motion"]
            stats["controlled_shift"] = stats["shift"] - controls[n,m,s,tau,target]
            for key in ("final_flipped_faces","ever_flipped_faces","inward_contact_faces"):
                stats[key] = int(row[key])/int(row["total_faces"])
            for metric,val in stats.items():
                indexed = cells[n,m,tau,target,metric]
                if s in indexed:
                    raise ValueError(f"duplicate {n,m,tau,target,metric,s}")
                indexed[s] = val
            pairs[n,m,target,s][tau] = stats["shift"]
    for (n,m,target,s), shifts in pairs.items():
        # shortfall = c - observed paired shift = fast shift minus slow shift
        cells[n,m,"paired",target,"shortfall"][s] = shifts[2.] - shifts[.5]
        cells[n,m,"paired",target,"fast_minus_4slow"][s] = shifts[2.] - 4*shifts[.5]
        cells[n,m,"paired",target,"rate4_minus_4rate1"][s] = shifts[4.] - 4*shifts[1.]
        controlled = {tau: cells[n,m,tau,target,"controlled_shift"][s] for tau in TAUS}
        for metric, val in [("controlled_shortfall",controlled[2.] - controlled[.5]),
                            ("controlled_fast_minus_4slow",controlled[2.] - 4*controlled[.5]),
                            ("controlled_rate4_minus_4rate1",controlled[4.] - 4*controlled[1.])]:
            cells[n,m,"paired",target,metric][s] = val
    # Both target runs reuse each seed; difference their paired shortfalls before
    # uncertainty estimation. Positive means adding the cosine increases the bias.
    for (n,m,target,s) in pairs:
        if target == "constant":
            oscillating = cells[n,m,"paired","1+cos","shortfall"][s]
            constant = cells[n,m,"paired","constant","shortfall"][s]
            cells[n,m,"paired","cosine_effect","shortfall_difference"][s] = oscillating - constant
    expected = [(n,m,tau,target) for n in GRIDS for m in WIDTHS for tau in TAUS for target in TARGETS]
    for key in expected:
        if set(cells[(*key,'shift')]) != set(range(seeds)):
            raise ValueError(f"incomplete seed cohort for {key}")
    with (output/"antisymmetric_grid_scaling.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=["m","target","metric","mean","se","lo","hi"])
        writer.writeheader()
        ns = np.array([n for n in GRIDS if n >= 5])
        design = np.column_stack((np.ones(len(ns)), ns))
        for m in WIDTHS:
            for target in TARGETS:
              for estimate in ("shortfall","controlled_shortfall"):
                mat = np.array([[cells[n,m,"paired",target,estimate][s]
                                 for s in range(seeds)] for n in ns])
                intercept, slope = np.linalg.lstsq(design,np.sqrt(m)*mat,rcond=None)[0]
                for metric, values in [("intercept",intercept),("slope",slope)]:
                    writer.writerow(dict(m=m,target=target,metric=f"{estimate}_{metric}",**mean_se_ci(values)))
    curves = defaultdict(list)
    with (output/"antisymmetric_cells.csv").open("w",newline="") as f:
        writer = csv.DictWriter(f, fieldnames=["n","m","tau","target","metric","seeds","mean","se","lo","hi"])
        writer.writeheader()
        for (n,m,tau,target,metric),indexed in cells.items():
            vals=np.array([indexed[s] for s in range(seeds)])
            writer.writerow(dict(n=n,m=m,tau=tau,target=target,metric=metric,seeds=seeds,**mean_se_ci(vals)))
            if metric in ("shift","motion","shortfall","controlled_shift","controlled_shortfall"):
                curves[n,tau,target,metric].append((m, vals))
    rng = np.random.default_rng(7781)
    draws = rng.integers(seeds,size=(3000,seeds))
    with (output/"antisymmetric_exponents.csv").open("w", newline="") as f:
        writer=csv.DictWriter(f,fieldnames=["n","tau","target","metric","widths","alpha","bootstrap_lo","bootstrap_hi","sign_stable_fraction"])
        writer.writeheader()
        for (n,tau,target,metric),vals in curves.items():
            vals.sort(key=lambda z:z[0])
            for selection in [vals, vals[-3:]]:
                ms = np.array([m for m,_ in selection])
                mat=np.stack([v for _,v in selection])
                means=mat.mean(axis=1)
                bootstrap=mat[:, draws].mean(axis=-1)
                coherent=(np.all(bootstrap>0,axis=0) | np.all(bootstrap<0,axis=0))
                x = np.log(ms)
                regression=(x-x.mean()) / ((x-x.mean())**2).sum()
                alpha=lo=hi=""
                if np.all(means>0) or np.all(means<0):
                    alpha = -regression @ np.log(np.abs(means))
                    if coherent.mean()>=.975:
                        lo,hi=np.quantile(-regression @ np.log(np.abs(bootstrap[:,coherent])), [.025,.975])
                writer.writerow(dict(n=n,tau=tau,target=target,metric=metric,widths="-".join(map(str,ms)),
                                     alpha=alpha,bootstrap_lo=lo,bootstrap_hi=hi,
                                     sign_stable_fraction=coherent.mean()))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--seeds",default=24,type=int)
    parser.add_argument("--control",type=Path)
    args=parser.parse_args()
    analyze(args.raw,args.output,args.seeds,args.control or args.raw.with_name("antisymmetric_control.csv"))
