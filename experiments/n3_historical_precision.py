"""Analyze the preregistered 512 independent historical-width extrapolators and calibration strata."""
import argparse
from pathlib import Path
import numpy as np
from scipy.stats import t
from n3_joint_inference import read, raw_table, event_table, event_shift, full
from n3_width_models import save

WIDTHS=(2**23,2**25)
REFERENCE=1.3047150202


def checked_fresh(folder):
    table=raw_table(folder,'n3-historical-precision',128)
    keys={(m,s,tau) for m in WIDTHS for s in range(2000,2512) for tau in (.5,2.)}
    if set(table)!=keys:raise ValueError(f'Expected {len(keys)} fresh endpoints, got {len(table)}')
    for row in table.values():
        m=int(row['m']);rms=float(row['rms']);errors=[float(row[f'grid_error{i}']) for i in range(3)]
        if not (abs(np.linalg.norm(errors)/np.sqrt(3)-rms)<1e-14 and rms<=1e-13 and float(row['time'])<=1027):
            raise ArithmeticError(f'Fresh stop or grid errors failed at {(m,row["seed"],row["tau"])}')
        expected=np.sqrt(m)*(9*(float(row['Y'])-float(row['Z']))-float(row['linear_control'])-float(row['quadratic_control']))-float(row['flux'])+float(row['finite_center'])
        np.testing.assert_allclose(expected,float(row['adjusted']),rtol=0,atol=2e-12)
    return np.array([[full(table,m,s) for m in WIDTHS] for s in range(2000,2512)])


def calibrations(folder):
    base=raw_table(folder,'n3_step_ladder',128);fine=raw_table(folder,'n3_step_ladder',256)
    wave=event_table(folder,('n3_event_finite','n3_event_holdout'))
    old_obs=sorted(read(folder/'n3_event_holdout_analysis.csv'),key=lambda r:int(r['seed']))
    if [int(r['seed']) for r in old_obs]!=list(range(24,36)):raise ValueError('Incomplete historical cohort')
    old=[]
    for row in old_obs:
        seed=int(row['seed']);event=[event_shift(base,wave,m,seed) for m in WIDTHS]
        physical=[2*(full(fine,m,seed)-full(base,m,seed)) for m in WIDTHS]
        old.append([float(row['old_intercept']),float(row['event_intercept']),*event,*physical])
    hold=raw_table(folder,'n3-width-holdout',128);hold_events=event_table(folder,('n3-width-holdout-event',))
    extra=np.array([[event_shift(hold,hold_events,WIDTHS[1],s)] for s in range(100,106)])
    fine_event={(int(r['m']),int(r['seed']),float(r['tau'])):float(r['Y'])+float(r['projection']) for r in read(folder/'n3_event_fine.csv') if float(r['step'])==1/128}
    one_fine=[event_shift(base,fine_event,m,24)-event_shift(base,wave,m,24) for m in WIDTHS]
    return np.array(old),extra,2*one_fine[1]-one_fine[0]


def boot_means(rows,rng,ndraws):
    n=len(rows);chunks=[rows.mean(0,keepdims=True)]
    for k in range(0,ndraws,512):
        idx=rng.integers(n,size=(min(512,ndraws-k),n));chunks.append(rows[idx].mean(1))
    return np.vstack(chunks)


def check_raw_reference(folder,reference):
    raw={(int(r['m']),float(r['tau'])):r for r in read(reference) if r['stop']=='tight' and int(r['seed'])==2000}
    stream={(int(r['m']),float(r['tau'])):r for r in read(folder/'n3-historical-precision.csv') if int(r['seed'])==2000}
    assert set(raw)==set(stream)=={(m,tau) for m in WIDTHS for tau in (.5,2.)}
    for field,tol in (('Y',1e-14),('linear_control',1e-13),('quadratic_control',1e-15),('flux',1e-12),('adjusted',1e-9),('radial',1e-18)):
        error=max(abs(float(r[field])-float(stream[k][field])) for k,r in raw.items())
        if error>tol:raise ArithmeticError((field,error))
        print('dense reference',field,error)


def analyze(folder):
    new=checked_fresh(folder);historical,extra,event_fine_delta=calibrations(folder)
    save(folder/'n3-historical-precision-families.csv',[
        dict(seed=s,F_8m=small,F_32m=large,two_width=2*large-small)
        for s,(small,large) in zip(range(2000,2512),new)])
    rng=np.random.default_rng(371612);ndraws=19999
    sf,bf,s2,b2,sb=boot_means(np.column_stack([new,new[:,0]**2,new[:,1]**2,new.prod(1)]),rng,ndraws).T
    historical_h64,historical_event,old_small,old_big,half_small,half_big=boot_means(historical,rng,ndraws).T
    extra_big=boot_means(extra,rng,ndraws)[:,0]
    corr_small=old_small;corr_large=(12*old_big+6*extra_big)/18
    heun=2*bf-sf;dc=2*corr_large-corr_small;corrected=heun+dc
    terms={
        'historical_heun64':historical_h64,'historical_event':historical_event,
        'published_minus_reference':historical_h64-REFERENCE,
        'historical_time_step':historical_h64-historical_event,
        'historical_sampling_difference':historical_event-corrected,
        'population_extrapolation_bias':corrected-REFERENCE,
        'fresh_mean_8m_heun128':sf,'fresh_mean_32m_heun128':bf,
        'fresh_width_sample_covariance':(sb-sf*bf)*len(new)/(len(new)-1),
        'fresh_width_sample_correlation':(sb-sf*bf)/np.sqrt((s2-sf*sf)*(b2-bf*bf)),
        'fresh_two_width_heun128':heun,
        'event_correction_8m':corr_small,'event_correction_32m':corr_large,'two_width_event_correction':dc,
        'corrected_mean_8m':sf+corr_small,'corrected_mean_32m':bf+corr_large,
        'corrected_two_width':corrected,
        'two_width_step_halving_correction':2*half_big-half_small,
        'step_halving_two_width':heun+2*half_big-half_small,
        'corrected_with_seed24_finer_event':corrected+event_fine_delta,
    }
    np.testing.assert_allclose(terms['historical_time_step']+terms['historical_sampling_difference']+terms['population_extrapolation_bias'],terms['published_minus_reference'],rtol=0,atol=1e-13)
    rows=[]
    for label,a in terms.items():
        lo,hi=np.quantile(a[1:],[.025,.975]);rows.append(dict(quantity=label,interval='stratified_bootstrap',estimate=a[0],se=np.std(a[1:],ddof=1),lo=lo,hi=hi))
    h=2*new[:,1]-new[:,0];se=np.std(h,ddof=1)/np.sqrt(len(h));q=t.ppf(.975,len(h)-1)
    rows.append(dict(quantity='fresh_two_width_heun128',interval='paired_student',estimate=h.mean(),se=se,lo=h.mean()-q*se,hi=h.mean()+q*se))
    rows.append(dict(quantity='seed24_event_h128_minus_h32',interval='single_family',estimate=event_fine_delta,se='',lo='',hi=''))
    save(folder/'n3-historical-precision-decomposition.csv',rows)
    for row in rows:
        print(row['quantity'],row['interval'],row['estimate'],row['lo'],row['hi'])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--directory',type=Path,default=Path('results-next'))
    parser.add_argument('--raw-reference',type=Path,help='Optional independent n3_step.py tight endpoints for seed 2000')
    args=parser.parse_args()
    if args.raw_reference:check_raw_reference(args.directory,args.raw_reference)
    analyze(args.directory)
