"""Arb enclosure of the paired one-face coefficient on all odd grids from 7 to 99."""
from flint import arb, ctx


def certified_bounds(n, tau):
    pi = arb.pi()
    angles = [2*pi*i/n for i in range(n)]
    distances = [2*pi*min(i,n-i)/n for i in range(n)]
    cosines = [t.cos() for t in angles]
    row = [(t.sin() + (1+tau)*(pi-t)*t.cos())/(2*pi) for t in distances]
    l0 = sum(row)/n
    l1 = sum(k*c for k,c in zip(row,cosines))/n
    assert l0 > l1 and l1 > 0
    b = (2+tau)/(pi*pi*l0)
    total, error = arb(0), arb(0)
    for t,c in zip(angles,cosines):
        mag = abs(c).max(abs(1+c))
        for sign in (-1,1):
            C = abs((c + sign*t.sin()*(pi/n).tan()/n)/4)
            if C > mag/(2*n):
                total += C*(1/(l1*(l0+l1))+c/(2*l1*l1))
            else:
                # Also valid on a regular face obscured by a rounding ambiguity.
                v = C + mag/(2*n)
                error += (4*n*C + mag)*v/(2*l1*l1)
    factor = b*tau*tau/(2*pi*n)
    return factor*(total-error), factor*(total+error)


def main():
    ctx.prec = 192
    floor = arb('0.11684')
    for n in range(7,101,2):
        slo, shi = certified_bounds(n, arb(1)/2)
        flo, fhi = certified_bounds(n, arb(2))
        assert flo-shi > floor, f'paired enclosure failed on grid {n}'
    print('Arb at 192 bits verified normalized paired coefficient > 0.11684 for all 47 odd grids 7..99.')


if __name__ == '__main__':
    main()
