"""Compare the original gap, step error, cohort contrast and high-width extrapolation."""
import argparse
from pathlib import Path

import numpy as np

from n3_joint_inference import POWERS, read, resample, strata
from n3_width_models import save


def analyze(folder):
    groups, _ = strata(folder)
    historical = sorted(read(folder/'n3_event_holdout_analysis.csv'), key=lambda r:int(r['seed']))
    if [int(r['seed']) for r in historical] != list(range(24,36)):
        raise ValueError('Incomplete historical matched cohort')
    kappa = 1.3047150202
    inputs = []
    for idx, arr in enumerate(groups):
        corrected = arr[:,0,:] + arr[:,1,:]
        values = {p:corrected[:,j] for j,p in enumerate(POWERS)}
        low = 2*values[25]-values[23]
        high = 2*values[29]-values[27]
        # Only the last stratum is shared with the historical step calibration.
        original = np.zeros(len(arr))
        event = np.zeros(len(arr))
        if idx==len(groups)-1:
            original = np.array([float(r['old_intercept']) for r in historical])
            event = np.array([float(r['event_intercept']) for r in historical])
        inputs.append(np.column_stack((original,event,low,high)))
    common, _ = resample(inputs,9999,np.random.default_rng(308069))
    old,event,low,high = common.T
    terms = {
        'published_minus_reference':old-kappa,
        'historical_time_step':old-event,
        'historical_minus_independent_at_original_widths':event-low,
        'original_widths_minus_largest_widths':low-high,
        'remaining_high_width_extrapolation':high-kappa,
    }
    np.testing.assert_allclose(sum(list(terms.values())[1:]),terms['published_minus_reference'],atol=1e-13)
    terms.update(independent_original_width_intercept=low,independent_high_width_intercept=high)
    rows=[]
    for name, sample in terms.items():
        lo,hi=np.quantile(sample[1:],[.025,.975])
        rows.append(dict(quantity=name,estimate=sample[0],se=sample[1:].std(ddof=1),lo=lo,hi=hi))
    save(folder/'n3-gap-decomposition.csv',rows)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--folder',type=Path,default=Path('results-next'))
    analyze(parser.parse_args().folder)
