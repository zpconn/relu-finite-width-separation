"""Render the three empirical figures from the release CSVs.

Run with Python 3, NumPy and Matplotlib (Agg). The archived render uses
Matplotlib 3.10.8, NumPy 2.4.4 and Pillow 13.0.0. --check regenerates the
PNG bytes in memory and compares each file with the archived version.
"""
import argparse
import csv
from io import BytesIO
from math import isclose, sqrt
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.lines import Line2D
from matplotlib.ticker import FormatStrFormatter

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "paper" / "figures"
WIDEST = 524_288
INK = "#192e38"
MUTED = "#52656a"
GREEN = "#00675e"
ORANGE = "#a54e20"
BLUE = "#34598a"
REFERENCE = "#58685b"
GRID = "#e0e5e4"
MARKS = [("o", GREEN), ("s", BLUE), ("^", ORANGE)]
WIDTH = 7.15


def table(path):
    with (ROOT / "experiments" / path).open(newline="") as data:
        return list(csv.DictReader(data))


def one(rows, **keys):
    selected = [r for r in rows if all(r[k] == str(v) for k, v in keys.items())]
    if len(selected) != 1:
        raise ValueError(f"Expected one archive row for {keys}, found {len(selected)}")
    return selected[0]


def interval(row, names, scale=1):
    middle, lo, hi = [float(row[k]) * scale for k in names]
    if not lo <= middle <= hi or not np.isfinite([middle, lo, hi]).all():
        raise ValueError(f"Invalid confidence interval {row}")
    return middle, lo, hi


def point(ax, y, estimate, marker="o", color=GREEN, open_face=False, zorder=3):
    mid, low, high = estimate
    return ax.errorbar(mid, y, xerr=[[mid-low], [high-mid]], fmt=marker,
                       markersize=4.7, color=color, linewidth=1.12, capsize=2.7,
                       markerfacecolor="white" if open_face else color,
                       markeredgecolor=color, markeredgewidth=1, zorder=zorder)


def symbol(marker, color, label, open_face=False):
    return Line2D([], [], color=color, marker=marker, linestyle="none",
                  markersize=4.9, markerfacecolor="white" if open_face else color,
                  label=label)


def style(ax):
    ax.spines[["left", "right", "top"]].set_visible(False)
    ax.spines["bottom"].set_color("#99a6a6")
    ax.tick_params(axis="x", length=3, width=.65, color="#99a6a6")
    ax.tick_params(axis="y", length=0, pad=6)
    ax.grid(axis="x", color=GRID, linewidth=.55)
    ax.set_axisbelow(True)


def activation():
    frozen = table("results/frozen-mirrored-trends.csv")
    smooth = table("results/activation-family-mirrored.csv")
    leaky = table("results/leaky-trends.csv")
    fig, axes = plt.subplots(3, 1, figsize=(WIDTH, 5.25), sharex=True,
                             gridspec_kw={"height_ratios": [2.0, 3.6, 2.5]})
    fig.subplots_adjust(left=.236, right=.978, top=.865, bottom=.103, hspace=.49)
    handles = [symbol(s, c, f"$N={n}$") for n, (s, c) in zip([3, 5, 7], MARKS)]
    handles.append(symbol("D", INK, "Joint fit across grids"))
    fig.legend(handles=handles, loc="upper center", bbox_to_anchor=(.51,.989),
               ncol=4, handletextpad=.15, columnspacing=1.4, frameon=False)

    specs = [
        ("Mirrored initialization · per-grid fits, six widths", ["Frozen gates", "Moving ReLU"]),
        ("Mirrored initialization · joint fits, four widest widths",
         ["Squared ReLU", "GELU", r"Softplus $\beta=2$", r"Softplus $\beta=5$", r"Softplus $\beta=20$"]),
        ("Gaussian initialization · per-grid fits, six widths",
         [r"LeakyReLU $\gamma=0.1$", r"LeakyReLU $\gamma=0.25$", r"LeakyReLU $\gamma=0.5$"]),
    ]
    for ax, (heading, names) in zip(axes, specs):
        style(ax)
        ax.set_title(heading, loc="left", pad=4, fontsize=9.1, fontweight="bold")
        ax.set_yticks(range(len(names)), names)
        ax.set_ylim(len(names)-.50, -.55)
        for alpha in [.5, 1.]:
            ax.axvline(alpha, color=REFERENCE, ls=(0, (3, 2)), lw=.9, zorder=1.5)
    for i, (n, (marker, color)) in enumerate(zip([3,5,7], MARKS)):
        offset = (i-1)*.19
        for y, flow, seeds in [(0, "global_frozen", 256),(1, "relu", 24)]:
            row = one(frozen, n=n, flow=flow, tau="paired", metric="total_adjusted",
                      m_min=512, m_max=WIDEST, seeds=seeds)
            point(axes[0], y+offset, interval(row, ["alpha","alpha_lo","alpha_hi"]), marker, color)
        for y, leak in enumerate([0.1, 0.25, 0.5]):
            row = one(leaky, n=n, gamma=leak)
            point(axes[2], y+offset, interval(row, ["alpha","low","high"]), marker, color)
    for y, (act, param) in enumerate([("relu2",0.),("gelu",0.),("softplus",2.),("softplus",5.),("softplus",20.)]):
        row = one(smooth, activation=act, param=param, min_width=8192, model="free")
        point(axes[1], y, interval(row, ["alpha","alpha_lo","alpha_hi"]), "D", INK)
    for ax in axes[:-1]:
        ax.spines["bottom"].set_visible(False)
        ax.tick_params(axis="x", length=0)
    axes[-1].set_xticks(np.arange(.4,1.21,.1))
    axes[-1].set_xlim(.35,1.215)
    axes[-1].set_xlabel(r"Fitted decay exponent $\alpha$ in $S_m \propto m^{-\alpha}$")
    return fig


def calibration():
    summary = table("results-next/n3-2b-calibration.csv")
    gate = one(table("results-next/n3-2b-gate.csv"))
    method = "h0_from_h1024"
    measures = [interval(one(summary, scheme=method, model=f"direct_{2**k}"),
                         ["estimate","lo","hi"]) for k in (27,29,31)]
    limit = interval(one(summary, scheme=method, model="three_widths_log_linear"), ["estimate","lo","hi"])
    ref = float(gate["reference"])
    band = [float(gate[k]) for k in ("lower_margin","upper_margin")]
    widened = interval(gate, ["primary","sensitivity_lo","sensitivity_hi"])
    assert tuple(float(gate[k]) for k in ("primary","primary_lo","primary_hi")) == limit
    assert isclose(band[0], ref*(1-float(gate["relative_margin"])))
    assert isclose(band[1], ref*(1+float(gate["relative_margin"])))
    assert band[0] < widened[1] <= limit[1] < limit[2] <= widened[2] < band[1]

    fig, ax = plt.subplots(figsize=(WIDTH, 2.90))
    fig.subplots_adjust(left=.255,right=.955,bottom=.24,top=.835)
    style(ax)
    ax.axvspan(*band, color="#e5eee9",zorder=-1)
    ax.axvline(ref, color=REFERENCE, ls=(0, (4, 2)), lw=1)
    ax.text(ref, 1.11, r"$\kappa_{\mathrm{mir}}^{\mathrm{mix}}(3) \approx 1.304715$  ·  band ±0.05%", ha="center", va="bottom",
            color=REFERENCE, transform=ax.get_xaxis_transform())
    ax.axhline(2.64, color=GRID, lw=.8)
    for y, val in enumerate(measures):
        point(ax,y,val)
    center, lo, hi = widened
    ax.plot([lo,hi], [3.25,3.25], lw=4.2, color="#eabf9f", solid_capstyle="butt", zorder=2)
    point(ax,3.25,limit, "D", ORANGE)
    ax.set_yticks([0,1,2,3.25],
                  [r"$m=2^{27}$  (134M)",r"$m=2^{29}$  (537M)",r"$m=2^{31}$  (2.15B)","Extrapolated limit"])
    ax.set_ylim(3.78,-.48)
    ax.set_xlim(1.30248,1.30555)
    ax.set_xticks([1.3025,1.3030,1.3035,1.3040,1.3045,1.3050,1.3055])
    ax.xaxis.set_major_formatter(FormatStrFormatter("%.4f"))
    ax.set_xlabel(r"Scaled signed shortfall $\sqrt{m}\,S_m$  ·  $N=3$, mirrored ReLU")
    return fig


def gaussian():
    soft = table("results-next/gaussian-bridge-softplus.csv")
    parent = table("results/gaussian-paired-cells.csv")
    comparisons = table("results/gaussian-kink-comparison.csv")
    prediction = table("results/gaussian-kink-summary.csv")
    matched = table("results/gaussian-kink-matched-summary.csv")

    fig, axes = plt.subplots(1,3, figsize=(WIDTH, 3.10), gridspec_kw={"width_ratios":[1,1.08,1.13]})
    fig.subplots_adjust(left=.065,right=.98,bottom=.31,top=.81,wspace=.37)
    names = ["A   Softplus-2", "B   ReLU", "C   ReLU, matched seeds"]
    for i, (ax, name) in enumerate(zip(axes, names)):
        style(ax)
        ax.set_title(name,loc="left",fontweight="bold",fontsize=9.2,pad=9)
        ax.set_yticks([3,5,7,9,11])
        ax.set_ylim(12.15,1.85)
        if i == 0:
            ax.set_ylabel("Grid size $N$")
        ax.axvline(0,color=REFERENCE,lw=.9,ls=(0,(3,2)),zorder=2)
    for n in [3,5,7]:
        row = one(soft,n=n)
        est = interval(row,["signed_widest","signed_lo","signed_hi"],1e4)
        paired = [r for r in parent if int(r["m"]) == WIDEST and int(r["n"]) == n and r["method"] != "iid"]
        assert len(paired) == 1
        assert np.allclose(est,interval(paired[0],["root_S","root_lo","root_hi"],1e4))
        point(axes[0],n,est)
    axes[0].set_yticks([3,5,7])
    axes[0].set_xticks([-1,0,1])
    axes[0].set_xlim(-1.18,1.30)
    axes[0].set_xlabel(r"$\sqrt{m}\,S_m$  ($10^{-4}$ units)")
    for n in [3,5,7,9,11]:
        sim = one(comparisons,n=n,m=WIDEST,component="kappa")
        point(axes[1],n-.19,interval(sim,["empirical","low95","high95"],sqrt(WIDEST)))
        theory = one(prediction,n=n)
        k = float(theory["kappa"])
        h = float(theory["kappa_rqmc_half95"])
        assert h > 0 and isclose(k, float(sim["model"])*sqrt(WIDEST))
        point(axes[1],n+.31,(k,k-h,k+h), "D", ORANGE, open_face=True)
        mrow = one(matched,n=n,m=WIDEST,step=.25,cohort="original",component="paired")
        assert mrow["samples"] == sim["samples"]
        assert isclose(float(mrow["difference"]),float(mrow["observed"])-float(mrow["prediction"]))
        point(axes[2],n,interval(mrow,["difference","low95","high95"]), "s",BLUE)
    axes[1].set_xlim(-.25,10.6)
    axes[1].set_xticks([0,2,4,6,8,10])
    axes[1].set_xlabel(r"$\sqrt{m}\,S_m$")
    axes[2].set_xlim(-.80,.09)
    axes[2].set_xticks([-.75,-.5,-.25,0])
    axes[2].set_xlabel("Motion − face prediction")
    fig.legend(handles=[symbol("o",GREEN,"Measured shortfall"),symbol("D",ORANGE,"Face prediction",True),
                        symbol("s",BLUE,"Matched discrepancy")],loc="lower center",
               bbox_to_anchor=(.51,.036),ncol=3,frameon=False,handletextpad=.2,columnspacing=1.6)
    return fig


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare regenerated PNG bytes with the release")
    args = parser.parse_args()
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":8.7,"axes.titlesize":9.3,
                         "axes.labelsize":9.1,"axes.labelcolor":INK,"text.color":INK,
                         "xtick.color":MUTED,"ytick.color":INK,"mathtext.fontset":"dejavusans",
                         "axes.labelpad":6,"savefig.facecolor":"white","savefig.dpi":300})
    for name, draw in [("activation-separation",activation),("calibration",calibration),("signed-gaussian",gaussian)]:
        fig = draw()
        buf = BytesIO()
        fig.savefig(buf,format="png",metadata={"Software":"circle-finite-width empirical figures"})
        plt.close(fig)
        path = OUT / f"{name}.png"
        if args.check:
            if path.read_bytes() != buf.getvalue():
                raise SystemExit(f"Regeneration differs: {path.relative_to(ROOT)}")
        else:
            OUT.mkdir(exist_ok=True)
            path.write_bytes(buf.getvalue())
        print(f"{'Verified' if args.check else 'Rendered'} {path.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
