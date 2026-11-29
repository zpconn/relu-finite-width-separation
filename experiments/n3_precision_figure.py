"""Render the finite-network calibration figure from archived interval estimates."""
import argparse
import csv
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FormatStrFormatter
import numpy as np

ROOT = Path(__file__).resolve().parent
INK = '#233746'
BLUE = '#176383'
HISTORICAL = '#536574'
NEW = '#334c79'
REFERENCE = '#93521d'
BAND = '#f4e3c7'
GRID = '#d8dfe1'


def read(path):
    with path.open(newline='') as stream:
        return list(csv.DictReader(stream))


def pick(rows, **criteria):
    matching = [r for r in rows if all(r[key] == value for key,value in criteria.items())]
    if len(matching) != 1:
        raise ValueError(f'Expected one result for {criteria}, received {len(matching)}')
    return matching[0]


def interval(row, value='estimate'):
    values = tuple(float(row[k]) for k in (value,'lo','hi'))
    if not values[1] <= values[0] <= values[2]:
        raise ValueError(f'Invalid confidence interval: {values}')
    return values


def inputs(final):
    folder = ROOT/'results-next'
    original = pick(read(ROOT/'results/boundary_transport_holdout_analysis.csv'),
                    target='1+cos',tau='paired',test='holdout_intercept')
    kappa = float(original['ref'])
    width_rows = [r for r in read(folder/'n3-joint-widths.csv') if r['scheme']=='corrected']
    direct = {int(r['m']):interval(r,'mean') for r in width_rows}
    if sorted(direct) != [2**p for p in range(15,30,2)]:
        raise ValueError('Incomplete corrected pooled finite-width series')
    event = read(folder/'n3_event_holdout_analysis.csv')
    if sorted(int(r['seed']) for r in event) != list(range(24,36)):
        raise ValueError('Incomplete original event correction')
    x = np.array([float(r['event_intercept']) for r in event])
    student_975_df11 = 2.200985160082949
    half = student_975_df11*x.std(ddof=1)/np.sqrt(len(x))
    groups = [('Original cohort  ·  12 families', HISTORICAL,
               [('Two widths, Heun', interval(original,'observed')),
                ('Two widths, event-corrected', (x.mean(),x.mean()-half,x.mean()+half))])]
    high = read(folder/'n3-537m-calibration.csv')
    groups.append(('537M cohort  ·  64 families', BLUE,
                   [(label,interval(pick(high,scheme='event_corrected',model=model))) for model,label in
                    [('two_widths','Two widths, inverse root'),('two_widths_annular','Two widths, fixed log'),
                     ('three_widths_log_linear','Three widths, free log')]]))
    if final:
        last = read(folder/'n3-2b-calibration.csv')
        scheme = 'h0_from_h1024'
        direct[2**31] = interval(pick(last,scheme=scheme,model='direct_2147483648'))
        groups.append(('2.15B cohort  ·  64 families', NEW,
                       [('Three widths, free log',interval(pick(last,scheme=scheme,model='three_widths_log_linear')))]))
    return kappa, direct, groups


def style(ax):
    ax.spines[['top','right']].set_visible(False)
    ax.tick_params(color='#9ca8ae', length=3, width=.7, pad=3)
    for s in ('left','bottom'):
        ax.spines[s].set_color('#aeb9be')
        ax.spines[s].set_linewidth(.7)
    ax.set_axisbelow(True)


def data_points(ax, direct):
    width = np.array(sorted(direct))
    mean, low, high = np.array([direct[m] for m in width]).T
    powers = np.log2(width)
    ax.plot(powers,mean,c=BLUE,lw=1.15,zorder=2)
    ax.errorbar(powers,mean,yerr=[mean-low,high-mean],fmt='o',ms=4.1,mfc=BLUE,mec=BLUE,
                color=BLUE,elinewidth=.95,capsize=2.5,zorder=3)
    if width[-1] == 2**31:
        ax.plot(powers[-1],mean[-1],marker='D',ms=5,c=NEW,ls='none',zorder=4)


def plot(kappa,direct,groups,output):
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':8.5,'text.color':INK,
                         'axes.labelcolor':INK,'xtick.color':INK,'ytick.color':INK,
                         'axes.unicode_minus':True, 'figure.facecolor':'white'})
    fig = plt.figure(figsize=(7.2,6.65))
    # A wide upper panel leaves room to magnify the largest measurements.
    fig.text(.115,.965,'A   Measured finite-width shortfall',weight='bold',size=11.5)
    ax = fig.add_axes([.115,.596,.84,.33])
    style(ax)
    ax.grid(axis='y',color=GRID,lw=.55)
    margin = .0005*kappa
    ax.axhspan(kappa-margin,kappa+margin,facecolor=BAND,edgecolor='none')
    ax.axhline(kappa,c=REFERENCE,ls=(0,(3,2)),lw=1.)
    ax.text(15.1,kappa+.0022,r'Predicted $\kappa_3$ = '+f'{kappa:.6f}',color=REFERENCE,fontsize=8.4)
    data_points(ax,direct)
    max_power = int(np.log2(max(direct)))
    ticks = np.arange(15,max_power+1,2)
    labels = {15:'32.8K',17:'131K',19:'524K',21:'2.10M',23:'8.39M',25:'33.6M',27:'134M',29:'537M',31:'2.15B'}
    ax.set(xticks=ticks,xticklabels=[labels[int(p)] for p in ticks],xlim=(14.6,max_power+.5),
           ylim=(1.235,1.311),yticks=[1.24,1.26,1.28,1.30],ylabel=r'$\sqrt{m}\, S_m(3)$',xlabel='Network width (neurons, log scale)')
    zoom = ax.inset_axes([.545,.16,.42,.48])
    for spine in zoom.spines.values():
        spine.set_color('#aeb9be')
        spine.set_linewidth(.7)
    zoom.set_facecolor('#ffffff')
    zoom.tick_params(length=2,pad=2,labelsize=7.5,color='#9ca8ae')
    zoom.axhspan(kappa-margin,kappa+margin,facecolor=BAND,edgecolor='none')
    zoom.axhline(kappa,color=REFERENCE,ls=(0,(3,2)),lw=.9)
    zoom.grid(axis='y',color=GRID,lw=.5)
    data_points(zoom,{m:r for m,r in direct.items() if m >= 2**25})
    high_ticks = np.arange(25,max_power+1,2)
    zoom.set(xticks=high_ticks,xticklabels=[labels[int(p)] for p in high_ticks],xlim=(24.6,max_power+.42),
             yticks=[1.302,1.304],ylim=(1.301,1.30565))
    zoom.yaxis.set_major_formatter(FormatStrFormatter('%.3f'))
    zoom.set_title('Largest widths',fontsize=7.75,pad=2,loc='left')

    fig.text(.115,.487,'B   Extrapolated infinite-width limit',weight='bold',size=11.5)
    box = [.373,.102,.46,.332]
    ax = fig.add_axes(box)
    labels_ax = fig.add_axes([.115,box[1],.25,box[3]],sharey=ax)
    num_ax = fig.add_axes([.844,box[1],.11,box[3]],sharey=ax)
    labels_ax.set_axis_off()
    num_ax.set_axis_off()
    labels_ax.text(0,1.035,'Cohort and width model',transform=labels_ax.transAxes,fontsize=8)
    num_ax.text(.96,1.035,'Estimate',ha='right',transform=num_ax.transAxes,fontsize=8)
    ax.text(.5,1.035,'Shaded band = ±0.05%',ha='center',transform=ax.transAxes,color=REFERENCE,fontsize=8)
    ax.axvspan(-.05,.05,color=BAND,lw=0)
    ax.axvline(0,color=REFERENCE,ls=(0,(3,2)),lw=1.)
    pos=0.
    all_intervals=[]
    for heading,color,rows in groups:
        labels_ax.text(0,pos,heading,va='center',weight='bold',fontsize=8.1,color=color)
        pos+=.84
        for label,(mean,lo,hi) in rows:
            labels_ax.text(.04,pos,label,va='center',fontsize=7.9)
            num_ax.text(.96,pos,f'{mean:.6f}',va='center',ha='right',fontsize=8.1)
            point,left,right = 100*(np.array([mean,lo,hi])/kappa-1)
            all_intervals.append((left,right))
            ax.errorbar([point],[pos],xerr=[[point-left],[right-point]],fmt='o',ms=4.8,
                        color=color,lw=1.25,capsize=2.6,zorder=3)
            pos+=.82
        pos+=.26
    ax.set_ylim(pos-.36,-.48)
    limits=np.array(all_intervals)
    ax.set_xlim(min(-.37,limits[:,0].min()-.009),max(.07,limits[:,1].max()+.009))
    style(ax)
    ax.spines['left'].set_visible(False)
    ax.grid(axis='x',color=GRID,lw=.5)
    ax.set_yticks([])
    ax.set_xticks([-.30,-.20,-.10,-.05,0,.05],['−0.30','−0.20','−0.10','−0.05','0','+0.05'])
    ax.tick_params(axis='x',labelsize=7.8)
    ax.set_xlabel(r'Difference from predicted $\kappa_3$ (%)',fontsize=8.5)
    fig.text(.115,.021,'Whiskers show 95% intervals. The dashed line marks the predicted coefficient in both panels.',size=8)
    fig.savefig(output,dpi=240,facecolor='white',metadata={'Software':'Matplotlib'})
    plt.close(fig)


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,default=ROOT/'results-next/n3-calibration.png')
    edition=p.add_mutually_exclusive_group()
    edition.add_argument('--interim',action='store_true',help='Reproduce the published 537M edition.')
    edition.add_argument('--require-final',action='store_true',help='Require the completed 2.15B calibration.')
    args=p.parse_args()
    final = args.require_final or (not args.interim and (ROOT/'results-next/n3-2b-calibration.csv').is_file())
    plot(*inputs(final),args.output)
