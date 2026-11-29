"""Plot held-out aggregate estimates and the radial source of their difference."""
import csv
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

root=Path(__file__).resolve().parents[1]
def rows(file):
    with (root/'results'/file).open() as f:
        return list(csv.DictReader(f))
summary=rows('frozen-extra-summary.csv')
radial=rows('frozen-radial-cumulative.csv')
fig, axes=plt.subplots(1,3,figsize=(13.2,3.8),layout='constrained')
for n,color in zip((3,5,7),('#1a6089','#b5522a','#36936a')):
    for ax,typ,scale in [(axes[0],'D',1.),(axes[1],'D_live',n*n)]:
        selected=[r for r in summary if int(r['n'])==n and r['readout']==typ]
        m=[int(r['m']) for r in selected]
        a=np.array([[float(r[k])/scale for r in selected] for k in ['m_lo','m_shortfall','m_hi']])
        ax.fill_between(m,a[0],a[2],color=color,alpha=.13,linewidth=0)
        ax.plot(m,a[1],color=color,marker='o',markersize=3,label=f'N = {n}')
        ax.set_xscale('log',base=2)
        ax.set_xlabel('Width m')
        ax.set_xticks([512,8192,131072],['512','8,192','131,072'])
    selected=[r for r in radial if int(r['n'])==n]
    radius=[float(r['rmax']) for r in selected]
    a=np.array([[float(r[k]) for r in selected] for k in ['share_lo','share','share_hi']])
    axes[2].fill_between(radius,a[0],a[2],color=color,alpha=.13,linewidth=0)
    axes[2].plot(radius,a[1],color=color,marker='o',markersize=3)
axes[0].set_ylabel('Width × shortfall')
axes[0].set_title('Frozen gates at prediction')
axes[1].set_ylabel('Width × shortfall / N²')
axes[1].set_title('Live ReLU at prediction')
axes[2].set_ylabel('Share of slope from r < threshold')
axes[2].set_xscale('log',base=2)
axes[2].set_xticks([1/128,1/32,1/8,1/2],['1/128','1/32','1/8','1/2'])
axes[2].set_xlabel('Initial hidden radius threshold')
axes[2].set_title('Live minus frozen log slope')
for ax in axes:
    ax.axhline(0,color='0.4',linewidth=.6)
    ax.spines[['right','top']].set_visible(False)
axes[0].legend(frameon=False,loc='best',fontsize=9)
fig.savefig(root/'results/frozen-diagnostics.png',dpi=170)
