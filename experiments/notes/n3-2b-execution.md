# Numerical checks at 2,147,483,648 neurons

The [registered cohort](n3-2b-design.md) uses independent PCG64 families 196–259 with shared prefixes across three widths. Every new width-$2^{31}$ network has $2^{30}$ independent Gaussian triples, each contributing its two mirrored members. All reported mean endpoints come from training the sampled finite networks. The control expectation is computed separately.

## Width representation

Python integers count triples, offsets and static-control block sizes. The streaming ABI uses signed 64-bit half-width, loaded and replayed counts, including bounds checks before accepting a chunk. The scale is computed as `sqrt(2. * half)`. Native near-neuron/member indices use `size_t`. The small mask indices and the maximum 1,051,648 time steps fit in native `int`. The checks construct handles for half-widths $2^{30}$, $2^{31}+17$ and $2^{32}+1$, reject an overfeed and reject a fit after a one-triple feed. They also verify the Python static block lengths sum to these half-widths. The production records test the full ingest, fit and replay paths at $2^{30}$ triples.

## Reduction and termination tests

Production computes the float64 Heun dynamics using the certified far-neuron Gram matrices and explicitly evolved near-neuron states. Initial permanent-mask Gram entries use sequential float64 addition. For the population readout it recovers the signed within-pair norm difference as a difference of squared norms divided by the sum of the two norms. It accumulates the pair totals and the radial shells in long double. Static control moments use float64 BLAS reductions in chunks of 65,536 and exactly 64 statistical blocks. The microscopic flux uses a separate chunked sum.

An independent arithmetic replay on width $2^{31}$, families 196 and 197 at $h=1/256$, changes four numerical operations together. It accumulates the initial permanent-mask Gram matrices in extended precision, sums the block-end residual directly in extended precision, and measures the population endpoint through the two signed products $a_+\|w_+\|+a_-\|w_-\|$ using extended-precision norms and accumulation. It uses chunks of 32,749 and accumulates the BLAS chunk sums and microscopic flux in extended precision. The ordinary Heun stages still use float64. On this platform long double has at least 64 significand bits. The comparison covers the complete training and readout pipeline and preserves all four paired endpoints. The per-component differences give observed sensitivities for these two draws.

The stopping rule checks training RMS at each certified block boundary. The first checkpoint at or below $10^{-13}$ and the physical horizon $H=1027$ are both possible terminal endpoints. The reported projection $p r=b\,\overline{f-y}$ uses the population kernel projection for the chosen rate. Subtracting $9\sqrt m\,p r$ gives the projected coefficient diagnostic. The termination table compares the direct and projected late endpoints per width and for both extrapolation functionals.

The four arithmetic reference endpoints took 264.4 seconds with two workers. Maximum reported process RSS was 530 MiB. The x86-64 replay used GCC 13.3.0, NumPy 2.5.2, SciPy 1.18.1 and 64 significand bits for long double. Rebuilding ordinary production mode after adding the alternate reductions reproduced the previously archived raw-array comparison byte for byte through $2^{23}$ neurons. The observed component differences were

| Coefficient-scale comparison | Maximum absolute change |
|---|---:|
| Population readout $9\sqrt m\,Y$ | $5.381\times10^{-8}$ |
| First static control $\sqrt m\,c_1$ | $3.008\times10^{-11}$ |
| Cross-block quadratic control $\sqrt m\,c_2$ | $2.983\times10^{-15}$ |
| Microscopic flux | $1.843\times10^{-14}$ |
| Adjusted single-rate coefficient | $5.384\times10^{-8}$ |
| Adjusted fast-minus-slow contrast | $7.689\times10^{-8}$ |
| Projection-corrected fast-minus-slow contrast | $4.435\times10^{-8}$ |

Family 196 at the slow rate reached $H=1027$ with RMS $1.558\times10^{-13}$ in production. The extended residual calculation stopped at $t=123.9375$ with RMS $4.369\times10^{-14}$. Its direct adjusted coefficient changed by $5.384\times10^{-8}$. Family 197 stopped at the same times for both numerical reductions. The raw endpoint and control components in these four examples reach magnitudes of 1.61 and 2.19 on the coefficient scale. The paired reduction comparison is empirical for these two families. [Four complete replays](../results-next/n3-width-2b-reductions.csv) · [component differences](../results-next/n3-2b-reduction-differences.csv)

## Completed endpoints

| Physical step | Matched families | Rate/width endpoints | Reached $H$ | Largest RMS | Largest $9\sqrt m\,\lvert pr\rvert$ |
|---|---:|---:|---:|---:|---:|
| 1/256 | 64 | 384 | 21 | $1.996\times10^{-13}$ | $4.607\times10^{-8}$ |
| 1/512 | 8 | 48 | 4 | $1.476\times10^{-13}$ | $3.978\times10^{-8}$ |
| 1/1024 | 4 | 24 | 1 | $1.678\times10^{-13}$ | $4.778\times10^{-8}$ |

All 456 endpoints enter the numerical checks. At $h=1/256$, zero endpoints capped at $2^{27}$, four capped at $2^{29}$ and seventeen capped at $2^{31}$. The largest absolute projection among the 17 capped $2^{31}$ endpoints is $4.607\times10^{-8}$ on the coefficient scale. The paired $2^{31}$ mean changes from 1.3042251372 to 1.3042251453 when the terminal projection is subtracted. The uncorrected three-width free-annular mean is 1.3049008384, and terminal projection gives 1.3049008525. Across the 64 individual three-width contrasts the maximum absolute adjustment is $2.219\times10^{-7}$. Step refinements involve nested subsets; the [calibration analysis](../n3_billion_validation.py) computes matched changes and their uncertainty. [Full stopping and projection table](../results-next/n3-2b-termination.csv)

## Replay

Run from the `experiments/` directory with a Python interpreter containing NumPy and SciPy. Generate into an empty destination. The primary and refined runners open fresh CSV files exclusively.

```sh
export OPENBLAS_NUM_THREADS=1
g++ -std=c++17 -O3 -fPIC -shared n3_step_stream.cpp -o /tmp/n3_step_stream.so
g++ -std=c++17 -O3 -DN3_REFERENCE_REDUCTIONS -fPIC -shared n3_step_stream.cpp -o /tmp/n3_step_stream_2b_reference.so
python n3_step_stream.py --library /tmp/n3_step_stream.so \
  --output results-next/n3-width-2b.csv --widths 134217728 536870912 2147483648 \
  --start-seed 196 --seeds 64 --workers 10 --step .00390625
python n3_2b_refinement.py --folder results-next --library /tmp/n3_step_stream.so --workers 4
python n3_step_stream.py --library /tmp/n3_step_stream_2b_reference.so \
  --output results-next/n3-width-2b-reductions.csv --widths 2147483648 \
  --start-seed 196 --seeds 2 --workers 2 --step .00390625 --chunk 32749 --reference-sums
python n3_2b_check.py --folder results-next --library /tmp/n3_step_stream.so
```

The checker verifies every registered key, frozen control, near-pair count, stopping condition, residual norm, radial shell sum and adjusted coefficient before writing the numerical summaries. The `--indices-only` option runs the 64-bit checks alone.

During the production run additional cores became available. Six workers separately replayed families 244–259 at $h=1/256$ and two workers replayed 201–203 at $h=1/512$, using the same primary binary, seeds, widths and chunk sizes. These tail shards can be joined as soon as the lower IDs are complete. `n3_2b_shard_merge.py` validates the registered grid and requires identical overlapping records before installing the complete CSV atomically. It retains the original producer's open inode for a later full-file comparison. At installation all 34 overlapping primary records and all 16 overlapping refinement records matched exactly. Both original producers later finished; their entire files were byte-identical to the assembled canonical files. The original ten-worker primary took 2,782.6 seconds (534 MiB maximum process RSS) and the four-worker nested refinements took 2,172.1 seconds (688 MiB). Each endpoint appears once in the result.
