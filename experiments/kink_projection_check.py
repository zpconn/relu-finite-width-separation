"""Compare forward endpoint and backward gate-moment integrals, then the matched simulation."""
import argparse
import csv
import itertools
import math
from pathlib import Path


def read(path):
    with open(path) as f:
        return list(csv.DictReader(f))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path,default=Path("results/kink_projection_check.csv"))
    opts=p.parse_args()
    coeff={(int(r["n"]), float(r["tau"]), r["target"]):r
           for r in read("results/kink_projection.csv")}
    keys=set(itertools.product((3,5,7,9,11,15),(.25,.5,1.,2.,4.),("constant","1+cos")))
    if coeff.keys()!=keys:
        raise ValueError("Missing projected coefficient")
    worst=0.
    cross={}
    for r in read("results/boundary_transport.csv"):
        key=(int(r["n"]),float(r["tau"]),r["target"])
        if key not in keys or float(r["tolerance"])!=1e-9: continue
        c=coeff[key]
        discrepancies=[float(c["single"])-float(r["scaled_shift_coefficient"]),
                       float(c["repelling_stick"])-float(r["repelling_stick_coefficient"])]
        worst=max(worst,*map(abs,discrepancies))
        cross[key]=discrepancies[0]
    if cross.keys()!=keys or worst>1e-8:
        raise ArithmeticError(f"independent transport comparison failed: {worst:g}")
    print(f"60 cells agree for each release rule; max absolute coefficient difference {worst:g}.")
    with opts.output.open("x",newline="") as out:
        w=csv.writer(out)
        w.writerow(("n","m","tau","target","statistic","predicted","observed","lo","hi","covers","quadrature_difference"))
        nrow=0
        for r in read("results/1d/antisymmetric_cells.csv"):
            kind=r["metric"]
            if kind not in ("controlled_shift","controlled_shortfall") or r["target"] not in ("constant","1+cos"):
                continue
            n,m=int(r["n"]),int(r["m"])
            if kind=="controlled_shift":
                key=(n,float(r["tau"]),r["target"])
                prediction=float(coeff[key]["single"])
                difference=cross[key]
            else:
                slow=(n,.5,r["target"]); fast=(n,2.,r["target"])
                prediction=float(coeff[fast]["single"])-float(coeff[slow]["single"])
                difference=cross[fast]-cross[slow]
            pred=prediction/math.sqrt(m)
            w.writerow((n,m,r["tau"],r["target"],kind,pred,r["mean"],r["lo"],r["hi"],
                        float(r["lo"])<=pred<=float(r["hi"]),difference))
            nrow+=1
        if nrow!=432: raise ValueError(f"Expected 432 calibration cells; found {nrow}")


if __name__=="__main__":
    main()
