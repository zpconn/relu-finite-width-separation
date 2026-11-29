# Independent 537-million-neuron calibration

The first diagnostic found a small positive Heun bias. The five-width model comparison on 64 independent families found that both the assumed shape and the seed cohort influence the 33.55M extrapolation. The forecasts for 134.22M were committed at `0a19a2f` before that holdout was run.

Use a fresh cohort of 64 Gaussian seed families, IDs 132 through 195. Run the true finite networks on the original three-node cosine target, both hidden rates, total widths $2^{25},2^{27},2^{29}$, with physical Heun step $1/256$. Use the same prefixes across widths within a family. Take the tight endpoint at the recorded RMS tolerance. The streaming implementation must reproduce the full network and centered estimators. It may use deterministic compression of groups certified to keep their masks and a second pass through precisely the same Gaussian draws. Width 536,870,912 contains 268,435,456 independent mirrored pairs.

At the largest widths compare the following four estimators using matched seed uncertainty:

- The direct coefficient-scale shortfall at each width. This estimates a finite-width quantity.
- The two-width intercept $2F(4m)-F(m)$. This cancels a term proportional to $m^{-1/2}$.
- The same intercept after removing the separately predicted annular term $L\,m^{-1/2}\log(\sqrt m)$, with $L$ fixed from geometry before observing the cohort. Any additional finite-network contribution of this order would change the result.
- The three-width intercept $F(m/4)-4F(m)+4F(4m)$, which cancels both $m^{-1/2}$ and $m^{-1/2}\log m$ with free amplitudes. This estimator uses neither $L$ nor the proposed limiting coefficient.

Retain all estimates and their pointwise intervals, including disagreements. Use directly matched event-aware checks on a subset of new draws to quantify numerical bias or carry it as systematic uncertainty. Distinguish a model-conditioned limit from a finite-width observation and a proven uniform remainder. Fit the full set of widths as a sensitivity check and use independent held-out forecasts to compare extrapolation forms. If precision at this cohort is insufficient, predeclare any larger-width test before running it.
