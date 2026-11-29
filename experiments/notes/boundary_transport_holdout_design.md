# Held-out width check

The calibration uses the 24 matched $N=3$ seed families 0–23, $h=1/64$, and widths 524,288, 2,097,152 and 8,388,608. For each family and target, regress its three scaled contrasts on $(1,1/\sqrt m)$ to predict the contrast at width 33,554,432. The microscopic coefficient plays no role in fitting that line. One timing run at width 33,554,432 uses seed 0; it does not enter the calibration, evaluation, or precision estimates.

The independent holdout uses seeds 24–35, both targets, and the same $h=1/64$, with matched endpoint observations at widths 8,388,608 and 33,554,432. Compare the calibration forecast with the direct holdout mean using the standard error of the difference across independent cohorts. Separately estimate the limiting intercept on each held-out seed as twice the largest-width observation minus the smaller-width observation. Compare those intercepts with the proposed coefficients using pointwise Student intervals. Check discretization on the first six held-out seed families by reducing $h$ from $1/64$ to $1/256$ at width 8,388,608.

Report the signed discrepancy, standard error, and interval before assessing decimal digits. A deliberately stringent precision criterion for the conditional asymptotic estimate is that the whole 95% interval for its relative discrepancy lie within $\pm0.05\%$. Also report whether the width model predicts the new width and whether step changes are negligible on that scale. These numerical checks have conditional meaning. A rigorous bound on the residual beyond the fitted $1/\sqrt m$ term is still required to transfer the margin to the mathematical limit. The centered microscopic control preserves the finite-width estimand with an exact finite-width expectation and does not constrain the limiting intercept.

The matched 2M/8M cosine-target intercept has seed SD 0.00619. Under the approximate halving of SD observed for a fourfold width increase, the new two-width intercept SD would be about 0.00310. A 95% normal half-width of 0.000652 would require about 87 independent holdout families before accounting for systematic error. The 12-family holdout tests the extrapolation and measures attainable precision before a run of that size. The single-family 32M benchmark took 68.5 s elapsed and 3.37 GiB peak RSS. A cost estimate for a larger design should use the observed holdout SD and account for the matched 8M copy and step refinement.

## What a remainder estimate would buy

Put $x=m^{-1/2}$ and let $F(x)$ be the continuous-time expected scaled contrast. For a twice differentiable continuation to $x=0$ with $\sup_{0\le x\le x_8}|F''(x)|\le B$, the two-width linear interpolation remainder at zero gives

$$|F(0)-(2F(x_{32})-F(x_8))|\le \tfrac12 B x_8 x_{32}=2^{-25}B,$$

where the widths are $2^{23}$ and $2^{25}$ and $x_8=2x_{32}$. For the mixed-target relative margin 0.0005, assigning one third of the error budget to width extrapolation would require $B\lesssim7297$. For the constant target the analogous number is approximately 3877. These are requirements on a uniform bound all the way to zero. A finite-difference curvature measured at three positive widths has no such implication by itself.

More generally, any fixed collection of sampled widths $x_j>0$ permits the perturbation $\delta\prod_j(1-x/x_j)$. It leaves all the sampled mean values unchanged and shifts the limiting value by $\delta$, even within the class of analytic functions of $x$. This observation concerns inference from finite measurements alone. The network dynamics could rule out such perturbations through a quantitative remainder theorem. Numerical width and step checks can reject an extrapolation and constrain practical errors but cannot supply that theorem's missing uniform bound.
