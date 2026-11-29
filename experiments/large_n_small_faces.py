"""Certified all-release transport enclosure for the two small grids, using Arb and dyadic endpoint bounds."""
import argparse
from pathlib import Path
import csv
from flint import arb, ctx
import numpy as np

SCALE = 2**28


def rounded(x, upper):
    y = x.upper().ceil() if upper else x.lower().floor()
    return int(y.unique_fmpz())


def advance(start, dl, dr, upper):
    """Extremal scalar inclusion endpoint at unit time, outward-rounded to the lattice."""
    def quotient(num, den):
        return -((-num)//den) if upper else num//den
    neg, pos = start<0, start>0
    if upper:
        at_zero = dr if dr>0 else (dl if dl<0 and dr<0 else 0)
    else:
        at_zero = dl if dl<0 else (dr if dl>0 and dr>0 else 0)
    end = np.where(neg, start+dl, np.where(pos, start+dr, at_zero))
    cross = neg & (end>0)
    if cross.any():
        end[cross] = quotient(dr*end[cross], dl) if dr>0 else 0
    cross = pos & (end<0)
    if cross.any():
        end[cross] = quotient(dl*(-end[cross]), -dr) if dl<0 else 0
    return end


def face(n, lam0, lam1, c, C, timesteps, bins_per_unit):
    # Physical velocities are divided by |d exp(-min(lambda)t)/dt|.
    slow = lam0.min(lam1)
    assert lam0 > lam1 or lam1 > lam0
    fast_index = 0 if lam0 > lam1 else 1
    exponent = lam0.max(lam1)/slow-1
    assert exponent>0
    max_travel = abs(C)/lam1 + (1/lam0+abs(c)/lam1)/(2*n)
    length = rounded(max_travel, True)+1
    assert length<16 and SCALE % bins_per_unit==0
    space_step = SCALE//bins_per_unit
    edges = np.arange(-length*SCALE,length*SCALE+space_step,space_step,dtype=np.int64)
    low = [edges[:-1].copy() for _ in range(2)]
    high = [edges[1:].copy() for _ in range(2)]
    multiplier = arb(SCALE)/(timesteps*slow)
    def velocities(z):
        A, B = (z**exponent, arb(1)) if fast_index==0 else (arb(1),z**exponent)
        half = (A+c*B)/(2*n)
        return [multiplier*(C*B-half),multiplier*(C*B+half)]
    previous = velocities(arb(1))
    for i in range(1,timesteps+1):
        current = velocities(arb(timesteps-i)/timesteps)
        balls = [a.union(b) for a,b in zip(previous,current)]
        for k, sign in enumerate((1,-1)):
            lo = [rounded(sign*v, False) for v in balls]
            hi = [rounded(sign*v, True) for v in balls]
            # Products in advance are restricted to an actual crossing, so the
            # numerator has magnitude at most max(|dl|,|dr|)^2.
            assert max(map(abs,lo+hi)) < 2**30
            low[k] = advance(low[k], *lo, False)
            high[k] = advance(high[k], *hi, True)
            assert np.all(low[k]<=high[k]) and max(abs(low[k]).max(), abs(high[k]).max())<2**36
        previous=current
    def abs_sums(lower,upper):
        abs_lo=np.maximum(0,np.maximum(lower,-upper))
        abs_hi=np.maximum(-lower,upper)
        assert int(abs_hi.max())*len(lower)<2**61
        return int(abs_lo.sum()), int(abs_hi.sum())
    p_lo,p_hi = abs_sums(low[0],high[0]); m_lo,m_hi = abs_sums(low[1],high[1])
    # Integrate terminal |z_plus|-|z_minus|, subtracting the reference linear term.
    baseline = length*(1/lam0+c/lam1)/n
    factor = arb(1)/(2*SCALE*bins_per_unit)
    return baseline-factor*(p_hi-m_lo), baseline-factor*(p_lo-m_hi)


def coefficient(n,tau,steps,bins):
    pi = arb.pi()
    t = [2*pi*i/n for i in range(n)]
    d = [2*pi*min(i,n-i)/n for i in range(n)]
    K = [(v.sin()+(1+tau)*(pi-v)*v.cos())/(2*pi) for v in d]
    l0,l1 = sum(K)/n, sum(k*v.cos() for k,v in zip(K,t))/n
    b = (2+tau)/(pi*pi*l0)
    lower,upper=arb(0),arb(0)
    for v in t:
        c=v.cos()
        # Reflection pairs (i, orientation+) with (-i, orientation-).
        C=(c+(pi/n).tan()*v.sin()/n)/4
        lo,hi=face(n,l0,l1,c,C,steps,bins)
        lower+=lo
        upper+=hi
    return lower*b*tau*tau/pi, upper*b*tau*tau/pi


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--steps',type=int,default=1024)
    p.add_argument('--bins',type=int,default=1024)
    p.add_argument('--output',type=Path,default=Path('results/large-n-small-certificate.csv'))
    args=p.parse_args()
    ctx.prec=160
    with args.output.open('w',newline='') as out:
        w=csv.writer(out);w.writerow(('n','time_steps','bins_per_unit','normalized_lower','normalized_upper'))
        for n in (3,5):
            sl,sh=coefficient(n,arb(1)/2,args.steps,args.bins)
            fl,fh=coefficient(n,arb(2),args.steps,args.bins)
            lo,hi=fl-sh,fh-sl
            print(f'N={n} normalized any-release coefficient within {lo}, {hi}')
            assert lo>0, 'increase time/space resolutions'
            # Decimal endpoints rounded outward for the record.
            w.writerow((n,args.steps,args.bins,rounded(100000*lo,False)/100000,rounded(100000*hi,True)/100000))


if __name__=='__main__':
    main()
