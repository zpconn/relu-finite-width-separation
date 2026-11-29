# Historical two-width calibration in 512 independent families

The event-corrected ensemble mean of the historical extrapolator is **1.304154 [1.303833, 1.304475]** at widths 8388608 and 33554432. It falls 0.000561 below the analytical reference 1.304715. The event-corrected original 12-family estimate, 1.301975, falls a further 0.002179 below the new ensemble estimate. Sampling accounts for about 80% of the corrected historical shortfall on these point estimates. The finite-width bias accounts for about 20%. [Numerical decomposition](../results-next/n3-historical-precision-decomposition.csv)

| Contribution to historical Heun estimate minus 1.304715 | Estimate | Paired, stratified 95% interval |
|---|---:|---:|
| Original numerical time step | +0.000232 | [+0.000204, +0.000264] |
| Original sample minus new ensemble at the same widths, event corrected | −0.002179 | [−0.003970, −0.000709] |
| Ensemble two-width extrapolation minus reference, event corrected | −0.000561 | [−0.000882, −0.000240] |
| Historical estimate minus reference | **−0.002508** | **[−0.004265, −0.001081]** |

The signed contributions sum in every joint bootstrap replicate, while the separate interval endpoints need not sum. The original time-step error moved the published value toward the reference. Both the sampling and extrapolation terms are distinguishable from zero in this design. The systematic term estimates the finite-width bias of the specified two-width formula relative to 1.304715. It does not establish a unique underlying subleading power.

Before the event correction, the fresh two-width mean is 1.304273. Its paired Student interval is [1.303951, 1.304596]. The two width observations have sample correlation 0.409. The extrapolated event-minus-Heun correction is −0.000119. Using the physical Heun step-halving correction instead gives 1.304158 [1.303838, 1.304479]. Refining the event correction by the observed seed-24 shift gives 1.304145. Both sensitivities are much smaller than the measured systematic two-width error. [Statistical and step sensitivities](../results-next/n3-historical-precision-decomposition.csv)

The previously derived annular contribution $A\log(\sqrt m)/\sqrt m$, with $A=-2.942396$, gives a two-width bias of $A\log(2)/\sqrt{2^{23}}=-0.000704$. This falls within the new interval for the total bias. Subtracting that fixed prediction from the ensemble estimate would give **1.304858 [1.304537, 1.305179]**, which includes 1.304715; this is a comparison to an existing mechanism and inherits its transfer assumptions. The primary two-width result above uses no fitted curvature correction. [Annular derivation](n3-log-audit.md)

## Matched simulation and uncertainty

The primary run uses 512 independent seeds 2000–2511. Within a seed, both rates share their initial neurons and the smaller network uses the same stream prefix as the larger one. For each width $m$, $F_m$ is fast minus slow after the original three centered controls. The estimator is $H=2F_{2^{25}}-F_{2^{23}}$. A fresh-family resample always keeps these four endpoints together. All networks reached the tight RMS criterion. Independent raw-array replays of seed 2000 matched all four streaming circle means exactly. Their adjusted measurements differed by at most $4.21\times10^{-11}$. [Frozen design](n3-historical-precision-design.md) · [Raw endpoints](../results-next/n3-historical-precision.csv) · [Family contrasts](../results-next/n3-historical-precision-families.csv)

The event adjustment uses 12 previously measured families at both widths and six more at the larger width. These measurements are independent of the fresh sample. In the historical decomposition the same 12 families supply both the original extrapolation and part of the event adjustment. The bootstrap resamples these contributions together. Intervals use 19,999 draws and include calibration sampling error. The paired Student interval gives a separate check on uncertainty in the fresh Heun expectation. A single additional sensitivity uses the event step 1/128 instead of 1/32 on seed 24. Its shift is applied to the ensemble estimate without treating one trajectory as a population uncertainty estimate. [Analysis](../n3_historical_precision.py) · [Full decomposition](../results-next/n3-historical-precision-decomposition.csv)

Run the streaming command in the frozen design and then the summary below. To recheck the four raw-array comparison endpoints, use the optional second command sequence.

Run the commands from the `experiments/` directory.

```sh
python n3_historical_precision.py --directory results-next
g++ -O3 -std=c++17 -shared -fPIC n3_step_solver.cpp -o /tmp/n3-historical-raw.so
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python n3_step.py --library /tmp/n3-historical-raw.so --output /tmp/n3-historical-check.csv --widths 8388608 33554432 --start-seed 2000 --seeds 1 --steps .0078125 --workers 1 --targets '1+cos'
python n3_historical_precision.py --directory results-next --raw-reference /tmp/n3-historical-check.csv
```
