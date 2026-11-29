"""Matched calibration comparisons using prespecified networks, widths and forecasts."""
import argparse
import csv
from pathlib import Path

import numpy as np

from n3_width_models import fitted_model, mean_draws, paired_table, save


def data(path):
    with path.open(newline='') as stream:
        return list(csv.DictReader(stream))


def contrast(folder):
    """Compare the exact historical two-width functional on two independent cohorts."""
    paths = [folder/'n3_step_ladder.csv', folder/'n3-width-independent.csv']
    results = []
    for metric in ('full','radial','tangent'):
        vectors = []
        for path in paths:
            m, _, obs = paired_table(path,1/128,'1+cos',metric)
            assert list(m[-2:])==[2**23,2**25]
            vectors.append(2*obs[:,-1]-obs[:,-2])
        old, new = vectors
        delta = old.mean()-new.mean()
        rng = np.random.default_rng(975634)
        boot = mean_draws(old[:,None],rng,9999)-mean_draws(new[:,None],rng,9999)
        low,high = np.quantile(boot[1:],[.025,.975])
        # The identical sampling design makes the seed labels exchangeable under the null.
        both = np.concatenate(vectors)
        perm = np.stack([rng.permutation(both) for _ in range(9999)])
        surrogate = perm[:,:len(old)].mean(axis=1)-perm[:,len(old):].mean(axis=1)
        p = (1+(abs(surrogate)>=abs(delta)).sum())/(1+len(perm))
        results.append(dict(metric=metric,step=1/128,old_n=len(old),new_n=len(new),
                            old=old.mean(),new=new.mean(),difference=delta,lo=low,hi=high,
                            perm_p=p))
    save(folder/'n3-cohort-contrast.csv',results)


def forecasts(folder, rng):
    m, _, training = paired_table(folder/'n3-width-independent.csv',1/128,'1+cos','full')
    mh, ids, observed = paired_table(folder/'n3-width-holdout.csv',1/128,'1+cos','full')
    assert ids==list(range(100,132)) and mh[-1]==2**27
    sample = mean_draws(training, np.random.default_rng(952527), 1999)
    held = mean_draws(observed[:,-1:],rng,1999)[:,0]
    logterm = next(float(r['total']) for r in data(folder/'n3-radial-log.csv')
                   if r['target']=='1+cos' and r['rate']=='paired')
    report = []
    for row in data(folder/'n3-width-models.csv'):
        if row['metric']!='full' or row['step']!='h128':
            continue
        used = m>=int(row['min_m'])
        fitted,_,_,_ = fitted_model(sample[:,used],m[used],row['model'],logterm,float(mh[-1]))
        predicted = fitted[:,1]
        np.testing.assert_allclose(predicted[0],float(row['forecast']),atol=1e-10,rtol=0)
        diff = held-predicted
        low,high = np.quantile(diff[1:],[.025,.975])
        report.append(dict(model=row['model'],min_m=row['min_m'],m=mh[-1],seeds=len(ids),
                           step=1/128,predicted=predicted[0],observed=held[0],
                           difference=diff[0],lo=low,hi=high,compatible=low<=0<=high))
    save(folder/'n3-134m-forecast-validation.csv',report)


def event_differences(flow, event, step):
    raw = {(int(r['m']),int(r['seed']),float(r['tau'])):float(r['Y'])
           for r in data(flow) if r['stop']=='tight' and float(r['step'])==step}
    d = {}
    for r in data(event):
        m,s,tau = int(r['m']),int(r['seed']),float(r['tau'])
        if tau in d.setdefault((m,s),{}):
            raise ValueError(f'Duplicate event data {r}')
        # The event solver archives the empirical-row projection of its remaining
        # deficit. Heun at the tight stop has RMS at most 1e-13.
        d[m,s][tau] = 9*np.sqrt(m)*(float(r['Y'])+float(r['projection'])-raw[m,s,tau])
    return {(m,s):r[2.]-r[.5] for (m,s),r in d.items()}


def validation(folder, high, rng):
    if high:
        name,event,step = 'n3-width-537m.csv','n3-width-537m-event.csv',1/256
        expected_widths, expected_seeds = [2**25,2**27,2**29], list(range(132,196))
    else:
        name,event,step = 'n3-width-holdout.csv','n3-width-holdout-event.csv',1/128
        expected_widths, expected_seeds = [2**23,2**25,2**27], list(range(100,132))
    ws, ids, obs = paired_table(folder/name,step,'1+cos','full')
    if list(ws)!=expected_widths or ids!=expected_seeds:
        raise ValueError('Missing independent validation families or widths')
    dp = event_differences(folder/name,folder/event,step)
    special = sorted({s for m,s in dp})
    measured_widths = expected_widths if high else expected_widths[1:]
    expected_pairs = {(m, s) for m in measured_widths for s in expected_seeds[:6]}
    if set(dp) != expected_pairs:
        raise ValueError('Incomplete matched event checks for the prespecified widths and seeds')
    # Distinct strata keep the covariance of a Heun draw and its own event correction.
    remain = mean_draws(obs[6:],rng,5999)
    # Use identical multiplicities for special draws and their event endpoints.
    event_matrix = np.array([[dp.get((int(m),s),0.) for m in ws] for s in special])
    parts = mean_draws(np.hstack((obs[:6],event_matrix)),rng,5999)
    heun = (len(special)*parts[:,:len(ws)]+(len(ids)-len(special))*remain)/len(ids)
    event_table = heun + parts[:,len(ws):]
    log_ref = next(float(r['total']) for r in data(folder/'n3-radial-log.csv')
                   if r['target']=='1+cos' and r['rate']=='paired')
    label = '537m' if high else '134m'
    rows = []
    for scheme,sample in [('heun', heun),('event_corrected',event_table)]:
        basis = np.log(np.sqrt(ws))/np.sqrt(ws)
        estimates = {f'direct_{m}':sample[:,i] for i,m in enumerate(ws)}
        estimates['two_widths'] = 2*sample[:,-1]-sample[:,-2]
        estimates['two_widths_annular'] = estimates['two_widths']-log_ref*(2*basis[-1]-basis[-2])
        estimates['three_widths_log_linear'] = sample @ np.array((1.,-4.,4.))
        estimates['three_widths_quadratic'] = sample @ (np.array((1.,-6.,8.))/3.)
        for model,values in estimates.items():
            # On the 134M cohort event checks did not include the smallest width.
            if not high and scheme=='event_corrected' and (model.startswith('three_') or model==f'direct_{ws[0]}'):
                continue
            low,highci = np.quantile(values[1:],[.025,.975])
            rows.append(dict(cohort=label,seeds=len(ids),step=step,scheme=scheme,model=model,
                             estimate=values[0],se=values[1:].std(ddof=1),lo=low,hi=highci))
    save(folder/f'n3-{label}-calibration.csv',rows)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--folder',type=Path,default=Path('results-next'))
    p.add_argument('--stage',choices=['forecast','134m','537m'],required=True)
    args=p.parse_args()
    rng=np.random.default_rng(98214)
    if args.stage=='forecast':
        contrast(args.folder)
        forecasts(args.folder,rng)
    else:
        validation(args.folder,args.stage=='537m',rng)
