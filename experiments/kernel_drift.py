"""Snapshot the layer-resolved empirical ReLU tangent kernel at fixed flow times."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

import antisymmetric as solver
from kernel_reference import gram, weight

TIMES = (0, 1, 4, 16, 64)
CHANNELS = ("readout", "hidden", "hidden_initial_gates")


def snapshot(params, x, original):
    """Grid Gram/n, population row/n, norm² of the quadrature defect, actual f and Y."""
    n, m = len(x), len(params)
    a = np.zeros((3, n, n))
    q = np.zeros((3, n))
    energy = np.zeros(3)
    f = np.zeros(n)
    population = 0.
    cosines = x @ x.T
    for off in range(0, m, 16384):
        chunk = slice(off, off + 16384)
        v = params[chunk]
        w, readout = v[:, 1:], v[:, 0]
        # Scalar-multiply-and-add follows the grouped C++ solver's gate decision.
        z = w[:, 0, None]*x[:, 0] + w[:, 1, None]*x[:, 1]
        gate = z > 0.
        h = z.clip(0)
        radius = np.hypot(w[:, 0], w[:, 1])
        mu = radius / np.pi
        direction = np.divide(w, (np.pi*radius)[:, None], out=np.zeros_like(w),
                              where=radius[:, None] != 0.)
        a[0] += h.T @ h
        q[0] += mu @ h
        energy[0] += np.sum((mu - h.mean(axis=1))**2)
        f += readout @ h
        population += readout @ mu
        for k, gates in ((1, gate), (2, original[chunk])):
            g = readout[:, None] * gates
            a[k] += (g.T @ g) * cosines
            q[k] += np.einsum("i,ij,ij->j", readout**2, gates, direction @ x.T)
            discrepancy = direction - gates @ x / n
            energy[k] += np.sum(readout**2 * (discrepancy**2).sum(axis=1))
    return a/(n*m), q/(n*m), energy/m, f/np.sqrt(m), population/np.sqrt(m)


def run(task):
    n, m, seed, tau, h = task
    x, params = solver.initial_data(n, m, seed)
    y = 1 + x[:, 0]
    original = (params[:, 1, None]*x[:, 0] + params[:, 2, None]*x[:, 1]) > 0
    rows = []
    before = 0
    for t in TIMES:
        if t > before:
            steps = round((t-before)/h)
            if not np.isclose(steps*h, t-before):
                raise ValueError("step must divide each snapshot interval")
            if solver.FLOW(n, m, params, x, y, tau, h, steps, 0., None) != steps:
                raise RuntimeError("solver failed to reach the snapshot time")
        rows.append(snapshot(params, x, original))
        before = t
    return tuple(np.asarray(vals) for vals in zip(*rows))


def summarize(path, raw, widths, seeds, h):
    import csv
    from scipy.stats import t as student

    with path.open("x", newline="") as out:
        writer = None
        for n, (As, qs, es, fs, ys) in raw.items():
            x, _ = solver.initial_data(n, 2, 0)
            y = 1 + x[:, 0]
            for j, tau in enumerate((0.5, 2.)):
                b = weight(n, tau, "relu")
                eigen, vectors = np.linalg.eigh(gram(n, tau, "relu")/n)
                rker = -((np.exp(-np.outer(TIMES, eigen)) * (vectors.T @ y)) @ vectors.T)
                for k, m in enumerate(widths):
                    # (seed, time, channel, ...)
                    a = As[:, k, j] - As[:, k, j, :1]
                    q = qs[:, k, j] - qs[:, k, j, :1]
                    e = es[:, k, j] - es[:, k, j, :1]
                    r = fs[:, k, j] - y
                    for kind, i, ix in (("readout", 0, None), ("hidden", 1, None),
                                        ("hidden_frozen_gates", 2, None), ("hidden_gate_change", 1, 2)):
                        change = lambda vals: vals[:, :, i] if ix is None else vals[:, :, i]-vals[:, :, ix]
                        factor = 1 if i == 0 else tau
                        da, dq, de = (factor*change(v) for v in (a,q,e))
                        proj = dq - b*da.mean(axis=-2)
                        data = dict(n2_rate=-n*n*np.einsum("sti,sti->st", proj, r),
                                    n2_rate_kernel=-n*n*np.einsum("sti,ti->st", proj, rker),
                                    n2_rate_q_kernel=-n*n*np.einsum("sti,ti->st",dq,rker),
                                    n2_rate_constant=-n*n*proj.sum(axis=-1)*rker.mean(axis=1),
                                    alias_energy=de)
                        for mode in range(n//2+1):
                            v = np.exp(2j*np.pi*mode*np.arange(n)/n)/np.sqrt(n)
                            data[f"lambda_{mode}"] = np.einsum("i,stij,j->st",v.conj(),da,v).real
                        for l, time in enumerate(TIMES):
                            row = dict(n=n,m=int(m),tau=tau,time=time,h=h,seeds=len(seeds),channel=kind)
                            # All columns describe changes from time zero, retaining signed seedwise quantities.
                            for metric, sample in data.items():
                                val = sample[:,l]
                                ci = student.ppf(.975,len(val)-1)*val.std(ddof=1)/np.sqrt(len(val))
                                row[metric], row[metric+"_ci"] = val.mean(), ci
                            for mode in range(n//2+1, 3):
                                row[f"lambda_{mode}"] = row[f"lambda_{mode}_ci"] = ""
                            if writer is None:
                                writer = csv.DictWriter(out, fieldnames=row)
                                writer.writeheader()
                            writer.writerow(row)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library", required=True, type=Path)
    p.add_argument("--output", default="results/kernel_drift", type=Path)
    p.add_argument("--seeds", type=int, default=12)
    p.add_argument("--workers", type=int, default=3)
    p.add_argument("--widths", nargs="+", type=int, default=solver.WIDTHS)
    p.add_argument("--step", type=float, default=.25)
    opts = p.parse_args()
    seeds = list(range(opts.seeds))
    widths = opts.widths
    prefix = opts.output
    if opts.seeds < 2 or prefix.with_suffix(".npz").exists() or prefix.with_suffix(".csv").exists():
        raise ValueError("use a new output prefix and at least two seeds")
    raw = {}
    payload = dict(n=[3,5],m=widths,seed=seeds,tau=[.5,2.],time=TIMES,h=opts.step,channel=CHANNELS)
    with ProcessPoolExecutor(opts.workers, initializer=solver.setup, initargs=[opts.library]) as pool:
        for n in (3, 5):
            cases = [(n,m,s,tau,opts.step) for s in seeds for m in widths for tau in (.5, 2.)]
            arrays = [np.stack(v) for v in zip(*pool.map(run,cases))]
            raw[n] = [v.reshape((len(seeds),len(widths),2)+v.shape[1:]) for v in arrays]
            for k,v in zip(("A","q","energy","f","Y"), raw[n]):
                if not np.all(np.isfinite(v)):
                    raise RuntimeError("nonfinite snapshot")
                payload[f"{k}_{n}"] = v
    np.savez_compressed(prefix.with_suffix(".npz"), **payload)
    summarize(prefix.with_suffix(".csv"), raw, widths, seeds, opts.step)


if __name__ == "__main__":
    main()
