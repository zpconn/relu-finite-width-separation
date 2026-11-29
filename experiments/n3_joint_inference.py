"""Joint seed-stratified signed inference for the eight measured N=3 widths."""
import argparse
import csv
from pathlib import Path

import numpy as np

from n3_width_models import save

POWERS = np.arange(15, 30, 2)
WIDTHS = 2**POWERS
COHORTS = (
    ("n3-curvature-independent", range(1000, 1256), range(15, 24, 2), 128),
    ("n3-width-independent", range(36, 100), range(17, 26, 2), 128),
    ("n3-width-holdout", range(100, 132), (23, 25, 27), 128),
    ("n3-width-537m", range(132, 196), (25, 27, 29), 256),
)
MODELS = ("inverse_root", "quadratic", "log_only", "log_linear", "annular_log", "free_power",
          "log_linear_quadratic")
GAMMA = np.arange(7, 361)/200  # Identical search limits and resolution to n3_width_models.
SCHEMES = ("heun", "corrected", "physical_low")


def read(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def raw_table(folder, name, step):
    table = {}
    for r in read(folder/(name+".csv")):
        if r["target"] != "1+cos" or r["stop"] != "tight" or float(r["step"]) != 1/step:
            continue
        key = int(r["m"]), int(r["seed"]), float(r["tau"])
        if key in table:
            raise ValueError(f"Duplicate Heun endpoint {name} {key}")
        table[key] = r
    return table


def full(table, m, seed):
    return float(table[m, seed, 2.]["adjusted"]) - float(table[m, seed, .5]["adjusted"])


def event_table(folder, names):
    out = {}
    for name in names:
        for r in read(folder/(name+".csv")):
            if r["target"] != "1+cos" or float(r["step"]) != 1/32:
                continue
            key = int(r["m"]), int(r["seed"]), float(r["tau"])
            if key in out:
                raise ValueError(f"Duplicate event endpoint {key}")
            out[key] = float(r["Y"])+float(r["projection"])
    return out


def event_shift(raw, event, m, seed):
    fast = event[m, seed, 2.] - float(raw[m, seed, 2.]["Y"])
    slow = event[m, seed, .5] - float(raw[m, seed, .5]["Y"])
    return 9*np.sqrt(m)*(fast-slow)


def strata(folder, include_high=True):
    # Each entry is a within-stratum family contribution. Summing the stratum means
    # gives the common-width mean, and resampling a whole row preserves every overlap.
    nwidth = len(WIDTHS)
    cohorts = COHORTS if include_high else COHORTS[:3]
    counts = np.array([sum(len(ids) for _,ids,p,_ in cohorts if j in p) for j in POWERS])
    counts128 = np.array([sum(len(ids) for _,ids,p,h in cohorts if j in p and h==128) for j in POWERS])
    sources = [raw_table(folder, nm, h) for nm,_,_,h in cohorts]
    for table, (_, ids, pp,_) in zip(sources, cohorts):
        expected = {(2**p,seed,tau) for seed in ids for p in pp for tau in (.5,2.)}
        if set(table) != expected:
            raise ValueError(f"Amplitude cohort incomplete, missing {len(expected-set(table))} endpoints")
    calibration = [raw_table(folder,"n3_step_ladder",h) | raw_table(folder,"n3-curvature-step-extension",h)
                   for h in (128,256)]
    old_event = event_table(folder,("n3_event_finite","n3_event_holdout"))
    events = [event_table(folder,("n3-width-holdout-event",)), event_table(folder,("n3-width-537m-event",))]
    output = []
    # Columns are the mixed-Heun baseline and two alternative time-step corrections.
    for source,(_,ids,available,_),blocks in zip(sources, cohorts, ((256,), (64,), (6,26), (6,58))):
        start = ids.start
        for size in blocks:
            arr = np.zeros((size, 3, nwidth))
            for i,seed in enumerate(range(start,start+size)):
                for j,(power,m) in enumerate(zip(POWERS,WIDTHS)):
                    if power not in available:
                        continue
                    arr[i,0,j] = size/counts[j]*full(source,m,seed)
                    if 100 <= seed < 106 and power in (25,27):
                        delta = event_shift(source,events[0],m,seed)
                        # At 2^25 both the 12 historical and six validation seeds
                        # have an event-minus-h128 measurement; one common 18-seed correction.
                        fraction = 6/18 if power==25 else 1.
                        arr[i,1,j] = counts128[j]/counts[j]*fraction*delta
                        arr[i,2,j] = arr[i,1,j] if power==27 else 0.
                    if 132 <= seed < 138:
                        delta = event_shift(source,events[1],m,seed)
                        arr[i,1:,j] = (counts[j]-counts128[j])/counts[j]*delta
            output.append(arr)
            start += size
    old = np.zeros((12,3,nwidth))
    for i,seed in enumerate(range(24,36)):
        for j,(power,m) in enumerate(zip(POWERS[:6], WIDTHS[:6])):
            weight = counts128[j]/counts[j]
            physical = 2*(full(calibration[1],m,seed)-full(calibration[0],m,seed))
            old[i,2,j] = weight*physical
            if power < 23:
                old[i,1,j] = weight*physical
            else:
                fraction = 12/18 if power==25 else 1.
                old[i,1,j] = weight*fraction*event_shift(calibration[0],old_event,m,seed)
    output.append(old)
    return output, counts


def resample(groups, draws, rng):
    estimate = np.zeros(groups[0].shape[1:])
    replicates = np.zeros((draws,*estimate.shape))
    # Analytic covariance of the stratified sample mean, in all three coordinates.
    cov = np.zeros((estimate.size,estimate.size))
    for group in groups:
        n = len(group)
        flat = group.reshape(n,-1)
        mu = flat.mean(axis=0)
        estimate += mu.reshape(estimate.shape)
        multiplicities = rng.multinomial(n, np.full(n,1/n), size=draws)
        # The ordinary cluster bootstrap gives (n-1)/n times the sample-mean
        # variance. The finite-sample rescaling matters for the six-family event stratum.
        noise = (multiplicities/n)@(flat-mu)*np.sqrt(n/(n-1))
        replicates += (mu+noise).reshape(draws,*estimate.shape)
        cov += np.cov(flat,rowvar=False)/n
    return np.concatenate((estimate[None],replicates),axis=0), cov


def curve(table, cov, scheme):
    k = SCHEMES.index(scheme)
    nw = len(WIDTHS)
    H = np.zeros((nw,3*nw))
    H[:,:nw] = np.eye(nw)
    if k:
        H[:,k*nw:(k+1)*nw] = np.eye(nw)
    return table.reshape(len(table),-1)@H.T, H@cov@H.T


def design(widths, model, L):
    x = np.sqrt(widths[0]/widths)
    ell = np.log(np.sqrt(widths/widths[0]))
    common = [np.ones(len(x)), x]
    if model == "log_only":
        common[1] = x*np.log(np.sqrt(widths))
    if model in ("log_linear","log_linear_quadratic"):
        common.append(x*ell)
    if model in ("quadratic","log_linear_quadratic"):
        common.append(x*x)
    fixed = L*np.log(np.sqrt(widths))/np.sqrt(widths) if model=="annular_log" else np.zeros(len(x))
    return np.column_stack(common), fixed


def profile_power(y, widths, U):
    # Project away the constant first. Each candidate gamma then costs one scalar
    # projection. Refit the exponent on every bootstrap sample, including null draws.
    ones = U@np.ones(len(widths))
    unit = ones/np.linalg.norm(ones)
    yw = y@U.T
    y0 = yw@unit
    residual = yw-y0[:,None]*unit
    shapes = (widths[None,:]/widths[0])**(-GAMMA[:,None])
    xw = shapes@U.T
    x0 = xw@unit
    xc = xw-x0[:,None]*unit
    norms = np.linalg.norm(xc,axis=1)
    projections = residual@(xc/norms[:,None]).T
    idx = np.argmax(abs(projections),axis=1)
    b = projections[np.arange(len(y)),idx]/norms[idx]
    intercept = (y0-b*x0[idx])/np.linalg.norm(ones)
    fitted = intercept[:,None]+b[:,None]*shapes[idx]
    chi = np.square((y-fitted)@U.T).sum(axis=1)
    return intercept, fitted, chi, GAMMA[idx]


def fit(samples, cov, widths, model, L):
    X, fixed = design(widths, model, L)
    U = np.linalg.inv(np.linalg.cholesky(cov))
    W = U@X
    npar = X.shape[1] + (model=="free_power")
    if len(widths)<npar:
        return None
    beta = None
    if model=="free_power":
        intercept, fitted, chi, gamma = profile_power(samples,widths,U)
    else:
        A = np.linalg.pinv(W)@U
        beta = (samples-fixed)@A.T
        intercept = beta[:,0]
        fitted = beta@X.T+fixed
        chi = np.square((samples-fitted)@U.T).sum(axis=1)
    dof = len(widths)-npar
    null_p = ""
    if dof:
        if model=="free_power":
            surrogate = fitted[0]+samples[1:]-samples[0]
            simulated = profile_power(surrogate,widths,U)[2]
        else:
            null_residual = (samples[1:]-fitted[1:])-(samples[0]-fitted[0])
            simulated = np.square(null_residual@U.T).sum(axis=1)
        null_p = (1+np.count_nonzero(simulated>=chi[0]))/(len(simulated)+1)
    lo,hi = np.quantile(intercept[1:],[.025,.975])
    data = dict(nwidth=len(widths), parameters=npar, dof=dof, intercept=intercept[0], lo=lo, hi=hi,
                se=np.std(intercept[1:],ddof=1), chi2=chi[0], bootstrap_gof_p=null_p,
                gamma="", gamma_lo="", gamma_hi="", gamma_edge_mass="", log_amplitude="",
                log_amplitude_lo="", log_amplitude_hi="")
    if model=="free_power":
        data["gamma"] = gamma[0]
        data["gamma_lo"],data["gamma_hi"] = np.quantile(gamma[1:],[.025,.975])
        data["gamma_edge_mass"] = np.mean((gamma[1:]==GAMMA[0])|(gamma[1:]==GAMMA[-1]))
    if model in ("log_linear","log_linear_quadratic"):
        coefficient = beta[:,2]*np.sqrt(widths[0])
        data["log_amplitude"] = coefficient[0]
        data["log_amplitude_lo"],data["log_amplitude_hi"] = np.quantile(coefficient[1:],[.025,.975])
    return data, samples[0]-fitted[0]


def extrapolate(samples, cov, widths, model, L, target):
    U = np.linalg.inv(np.linalg.cholesky(cov))
    if model == "free_power":
        a, fitted, _, gamma = profile_power(samples, widths, U)
        return a + (fitted[:,0]-a)*(target/widths[0])**(-gamma)
    X, fixed = design(np.r_[widths,target], model, L)
    weights = X[-1]@np.linalg.pinv(U@X[:-1])@U
    return (samples-fixed[:-1])@weights+fixed[-1]


def prediction_checks(folder, draws, full_values, full_cov, L):
    low_groups, _ = strata(folder, include_high=False)
    raw, joint_cov = resample(low_groups, draws, np.random.default_rng(139155))
    low_values, low_cov = curve(raw,joint_cov,"corrected")
    holdout29, prospect31 = [], []
    for target, values, cov, out in ((2**29,low_values,low_cov,holdout29),
                                     (2**31,full_values,full_cov,prospect31)):
        for start in POWERS[:-1]:
            keep = (POWERS>=start)&(WIDTHS<target)
            for model in MODELS:
                X,_ = design(WIDTHS[keep],model,L)
                npar = X.shape[1] + (model=="free_power")
                if keep.sum() < npar:
                    continue
                prediction = extrapolate(values[:,keep],cov[np.ix_(keep,keep)],WIDTHS[keep],model,L,target)
                lo,hi = np.quantile(prediction[1:],[.025,.975])
                row = dict(min_m=2**start,model=model,target_m=target,training_widths=keep.sum(),
                           predicted=prediction[0],se=prediction[1:].std(ddof=1),lo=lo,hi=hi)
                if target==2**29:
                    # All 132--195 amplitudes and all of their event checks were excluded
                    # from the lower training matrix. The last-width observation only
                    # depends on those 64 families and their nested 6-family event subset.
                    difference = full_values[:,-1]-prediction
                    a,b = np.quantile(difference[1:],[.025,.975])
                    row.update(observed=full_values[0,-1],difference=difference[0],difference_lo=a,difference_hi=b)
                out.append(row)
    save(folder/"n3-joint-holdout-537m.csv",holdout29)
    save(folder/"n3-joint-forecast-2b.csv",prospect31)
    # Correlated single-width deletions challenge the quadratic model within its
    # seven-width primary range. Use joint draws to predict each omitted width.
    deleted = []
    for m in WIDTHS[1:]:
        keep = (WIDTHS>=2**17)&(WIDTHS!=m)
        values,cov=full_values[:,keep],full_cov[np.ix_(keep,keep)]
        data,_ = fit(values,cov,WIDTHS[keep],"quadratic",L)
        prediction = extrapolate(values,cov,WIDTHS[keep],"quadratic",L,m)
        index = np.flatnonzero(WIDTHS==m)[0]
        diff = full_values[:,index]-prediction
        low,high=np.quantile(diff[1:],[.025,.975])
        deleted.append(dict(omitted_m=m,intercept=data["intercept"],lo=data["lo"],hi=data["hi"],
                            bootstrap_gof_p=data["bootstrap_gof_p"],omitted_difference=diff[0],
                            difference_lo=low,difference_hi=high))
    save(folder/"n3-joint-quadratic-deletions.csv",deleted)


def billion_comparison(folder, draws):
    tables = [raw_table(folder,nm,h) for nm,h in (("n3-width-2b",256),("n3-width-2b-h512",512),
                                                   ("n3-width-2b-h1024",1024))]
    base = range(196,260)
    for rows,ids in zip(tables,(base,range(196,204),range(196,200))):
        expected = {(m,s,tau) for m in (2**27,2**29,2**31) for s in ids for tau in (.5,2.)}
        if set(rows)!=expected:
            raise ValueError("Incomplete 2B validation stratum")
    cohorts = []
    added_widths = np.array((2**27,2**29,2**31))
    for ids in (range(196,200),range(200,204),range(204,260)):
        arr = np.zeros((len(ids),2,3))
        for k,seed in enumerate(ids):
            coarse = np.array([full(tables[0],m,seed) for m in added_widths])
            arr[k] = len(ids)/64*coarse
            if seed < 204:
                fine = np.array([full(tables[1],m,seed) for m in added_widths])
                arr[k,0] += 2*(fine-coarse)*len(ids)/8
                arr[k,1] += (fine-coarse)*len(ids)/8
                if seed < 200:
                    finest = np.array([full(tables[2],m,seed) for m in added_widths])
                    arr[k,1] += 2*(finest-fine)
        cohorts.append(arr)
    testing,test_cov = resample(cohorts,draws,np.random.default_rng(396538))
    training,counts = strata(folder)
    raw, cov0 = resample(training,draws,np.random.default_rng(733159))
    samples, cov = curve(raw,cov0,"corrected")
    L = next(float(r["total"]) for r in read(folder/"n3-radial-log.csv")
             if r["target"]=="1+cos" and r["rate"]=="paired")
    result = []
    for row in read(folder/"n3-joint-forecast-2b.csv"):
        model = row["model"]
        keep = WIDTHS>=int(row["min_m"])
        pred = extrapolate(samples[:,keep],cov[np.ix_(keep,keep)],WIDTHS[keep],model,L,2**31)
        np.testing.assert_allclose(pred[0],float(row["predicted"]),rtol=0,atol=1e-13)
        for j,scheme in enumerate(("h0_from_h512","h0_from_h1024")):
            obs = testing[:,j,-1]
            diff = obs-pred
            lo,hi = np.quantile(diff[1:],[.025,.975])
            result.append(dict(model=model,min_m=row["min_m"],scheme=scheme,training_families=416,
                               test_families=64,predicted=pred[0],observed=obs[0],difference=diff[0],
                               difference_lo=lo,difference_hi=hi))
    save(folder/"n3-joint-2b-comparison.csv",result)
    # Keep all registered forecasts frozen. The following is secondary inference
    # after incorporating the fifth independent cohort, with its own paired steps.
    nine = np.r_[WIDTHS,2**31]
    counts9 = np.r_[counts,0]
    counts9[-3:] += 64
    old_weight = np.zeros((9,8))
    old_weight[:8] = np.diag(counts/counts9[:8])
    new_weight = np.zeros((9,3))
    new_weight[-3:] = np.diag(64/counts9[-3:])
    widths, matrices, fits = [], [], []
    for j,scheme in enumerate(("h0_from_h512","h0_from_h1024")):
        vals = samples@old_weight.T + testing[:,j]@new_weight.T
        sub = slice(3*j,3*j+3)
        K = old_weight@cov@old_weight.T + new_weight@test_cov[sub,sub]@new_weight.T
        for k,m in enumerate(nine):
            lo,hi = np.quantile(vals[1:,k],[.025,.975])
            widths.append(dict(scheme=scheme,m=m,amplitude_families=counts9[k],mean=vals[0,k],
                               se=np.sqrt(K[k,k]),lo=lo,hi=hi))
            for l,t in enumerate(nine):
                matrices.append(dict(scheme=scheme,m=m,other_m=t,covariance=K[k,l],
                                     correlation=K[k,l]/np.sqrt(K[k,k]*K[l,l])))
        for start in range(7):
            for model in MODELS:
                X,_ = design(nine[start:],model,L)
                if len(nine)-start <= X.shape[1]+(model=="free_power"):
                    continue
                data,_ = fit(vals[:,start:],K[start:,start:],nine[start:],model,L)
                fits.append(dict(scheme=scheme,min_m=nine[start],model=model,**data))
    save(folder/"n3-joint-2b-refit-widths.csv",widths)
    save(folder/"n3-joint-2b-refit-covariance.csv",matrices)
    save(folder/"n3-joint-2b-refits.csv",fits)


def study(folder, draws):
    groups, counts = strata(folder)
    raw, joint_cov = resample(groups,draws,np.random.default_rng(733159))
    L = next(float(r["total"]) for r in read(folder/"n3-radial-log.csv")
             if r["target"]=="1+cos" and r["rate"]=="paired")
    cells, matrices, fits, residuals = [], [], [], []
    for scheme in SCHEMES:
        values, cov = curve(raw,joint_cov,scheme)
        for j,m in enumerate(WIDTHS):
            lo,hi = np.quantile(values[1:,j],[.025,.975])
            cells.append(dict(scheme=scheme,m=m,amplitude_families=counts[j],mean=values[0,j],
                              time_correction=values[0,j]-raw[0,0,j],se=np.sqrt(cov[j,j]),lo=lo,hi=hi))
            matrices.extend(dict(scheme=scheme,m=m,other_m=m2,covariance=cov[j,k],
                                 correlation=cov[j,k]/np.sqrt(cov[j,j]*cov[k,k]))
                            for k,m2 in enumerate(WIDTHS))
        for start in range(len(WIDTHS)-1):
            widths = WIDTHS[start:]
            for model in MODELS:
                result = fit(values[:,start:],cov[start:,start:],widths,model,L)
                if result is None:
                    continue
                data, remaining = result
                label = dict(scheme=scheme,min_m=widths[0],model=model)
                fits.append({**label,**data})
                for m,error,sd in zip(widths,remaining,np.sqrt(np.diag(cov)[start:])):
                    residuals.append(dict(**label,m=m,residual=error,standardized=error/sd))
    for suffix,rows in [("widths",cells),("covariance",matrices),("fits",fits),("residuals",residuals)]:
        save(folder/f"n3-joint-{suffix}.csv",rows)
    values,cov = curve(raw,joint_cov,"corrected")
    prediction_checks(folder,draws,values,cov,L)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--folder",type=Path,default=Path("results-next"))
    parser.add_argument("--draws",type=int,default=7999)
    parser.add_argument("--stage",choices=("fit","validate-2b"),default="fit")
    args=parser.parse_args()
    if args.stage=="validate-2b":
        billion_comparison(args.folder,args.draws)
    else:
        study(args.folder,args.draws)
