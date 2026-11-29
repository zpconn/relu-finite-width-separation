"""Infinite-time residual bounds on typical mirrored N=3 initializations."""
import argparse
from math import erfc, exp, pi, sqrt
from pathlib import Path

from n3_validation import data
from n3_width_models import save


def bound(width, tau):
    # Exact finite-network gradient flow from f0=0 through the registered horizon.
    path = sqrt(1.5 * max(1, tau) * 1027 / 2)
    probability = exp(-.5)*erfc(1/sqrt(2))/12
    remaining = probability/2-((path+1)/.2)**2/width
    rate = tau*.8**2*remaining/3
    if rate<=0:
        raise ValueError('Width too small for the singleton-mask estimate')
    # At all stop times the parameter norm is at most 2 sqrt(m)+path.
    return rate, 9*(2*sqrt(width)+path+1)*sqrt(max(1,tau)/rate)/pi


def study(folder):
    report=[]
    for h, name, ids in [(256,'n3-width-2b',range(196,260)),(512,'n3-width-2b-h512',range(196,204)),
                         (1024,'n3-width-2b-h1024',range(196,200))]:
        source=data(folder/(name+'.csv'))
        observations={(int(r['m']),int(r['seed']),float(r['tau'])):r for r in source}
        widths=(2**27,2**29,2**31)
        expected={(m,s,tau) for m in widths for s in ids for tau in (.5,2.)}
        if len(source)!=len(expected) or set(observations)!=expected:
            raise ValueError('Incomplete billion-width stopping data')
        for seed in ids:
            values=[]
            for m in widths:
                tails=[]
                for tau in (.5,2.):
                    row=observations[m,seed,tau]
                    rms=float(row['rms'])
                    gap, factor=bound(m,tau)
                    tails.append(factor*rms)
                    report.append(dict(h=h,seed=seed,quantity='endpoint',m=m,tau=tau,
                                       rms=rms,minimum_gap=gap,absolute_tail_bound=tails[-1]))
                values.append(sum(tails))
            report.append(dict(h=h,seed=seed,quantity='three_widths_log_linear',m='',tau='',
                               rms='',minimum_gap='',absolute_tail_bound=sum(a*b for a,b in zip((1,4,4),values))))
    save(folder/'n3-2b-endpoint-bounds.csv',report)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--folder',type=Path,default=Path('results-next'))
    study(parser.parse_args().folder)
