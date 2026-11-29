"""Apply the registered two-billion-neuron calibration rule with numerical sensitivity."""
import argparse
from pathlib import Path

from n3_validation import data
from n3_width_models import save


def weights(scheme):
    """Signed weights on each full three-width seed observation."""
    weights = {(256, seed):1/64 for seed in range(196,260)}
    for seed in range(196,204):
        factor = 2 if scheme=='h0_from_h512' else 1
        weights[256,seed] -= factor/8
        weights[512,seed] = factor/8
    if scheme=='h0_from_h1024':
        for seed in range(196,200):
            weights[512,seed] -= 2/4
            weights[1024,seed] = 2/4
    if abs(sum(weights.values())-1)>1e-12:
        raise ValueError('Invalid zero-step mean weights')
    return weights


def analyze(folder):
    selected = {r['scheme']:r for r in data(folder/'n3-2b-calibration.csv')
                if r['model']=='three_widths_log_linear'}
    bounds = {(int(r['h']),int(r['seed'])):float(r['absolute_tail_bound'])
              for r in data(folder/'n3-2b-endpoint-bounds.csv')
              if r['quantity']=='three_widths_log_linear'}
    if len(bounds)!=76:
        raise ValueError('Incomplete continuation estimates')
    deltas = data(folder/'n3-2b-reduction-differences.csv')
    if len(deltas)!=4:
        raise ValueError('Missing independent arithmetic replays')
    # Use the largest arithmetic discrepancy of any one rate, then propagate
    # it in absolute value across both rates, all widths, and all step weights.
    per_rate = max(max(abs(float(r[x])) for x in ('adjusted_delta','corrected_delta')) for r in deltas)
    per_family = 2*(1+4+4)*per_rate
    candidates = ('h0_from_h512','h0_from_h1024')
    base_lo = min(float(selected[s]['lo']) for s in candidates)
    base_hi = max(float(selected[s]['hi']) for s in candidates)
    defect = max(abs(float(selected['linearity_residual'][x])) for x in ('lo','hi'))/3
    # The defect estimate is itself a combination of three measured endpoints.
    defect_tail = sum(bounds[256,s]+3*bounds[512,s]+2*bounds[1024,s] for s in range(196,200))/(4*3)
    truncation = max(sum(abs(w)*bounds[key] for key,w in weights(s).items()) for s in candidates)+defect_tail
    arithmetic = per_family*(max(sum(map(abs,weights(s).values())) for s in candidates)+2)
    lo,hi = base_lo-defect-truncation-arithmetic,base_hi+defect+truncation+arithmetic
    reference=1.3047150202
    margin=.0005*reference
    fine=selected['h0_from_h1024']
    location=float(fine['estimate'])
    primary_lo,primary_hi = float(fine['lo']),float(fine['hi'])
    save(folder/'n3-2b-gate.csv',[dict(reference=reference,relative_margin=.0005,
        lower_margin=reference-margin,upper_margin=reference+margin,primary=location,
        primary_lo=primary_lo,primary_hi=primary_hi,union_lo=base_lo,union_hi=base_hi,
        step_defect=defect,conditional_residual=truncation,arithmetic_sensitivity=arithmetic,
        sensitivity_lo=lo,sensitivity_hi=hi,
        primary_pass=primary_lo<=reference<=primary_hi and primary_lo>=reference-margin and primary_hi<=reference+margin,
        sensitivity_pass=lo<=reference<=hi and lo>=reference-margin and hi<=reference+margin,
        point_rounds_like_reference=format(location,'.3g')==format(reference,'.3g'),
        sensitivity_rounds_like_reference=format(lo,'.3g')==format(hi,'.3g')==format(reference,'.3g'))])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--folder',type=Path,default=Path('results-next'))
    analyze(parser.parse_args().folder)
