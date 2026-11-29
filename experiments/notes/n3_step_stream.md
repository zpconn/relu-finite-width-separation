# Two-pass simulation of very wide mirrored networks

A real $m=536{,}870{,}912$ network, seed 0, trained on $1+\cos u$ with both rates and physical Heun step $1/256$ took **62.79 seconds and 294.2 MiB peak RSS** on the study CPU. Initial sampling, gate grouping and controls took 20.35 s, training took 29.38 s and the population-mean replay took 12.75 s. The simulator kept 834,819 near-face pairs out of 268,435,456 independent initial triples. This single draw measures computational cost and is excluded from accuracy-cohort inference. [Benchmark endpoints](../results-next/n3_step_stream_benchmark.csv)

The first pass generates the actual prescribed PCG64 Gaussian triples in contiguous chunks. Every initial pair contributes to either a global group with its exact second moments or the explicit boundary band. The same scan accumulates readout and hidden NTK moments, population rows and sampled microscopic fluxes for both rates. The second-order static control uses the same 64 contiguous logical blocks as the in-memory implementation regardless of chunk size. Both rates train using the same initial descriptors and the existing stage-wise global gate certificate. The code retains the tightened endpoint states. A failed bulk certificate restarts from the same draws with a wider explicit band. The full width, readthrough counters and optional initial skip use 64-bit indexing.

The second pass regenerates the identical independent normal sequence to materialize the exact terminal group maps, readout-weighted population mean and radial shell contributions. A masked-neuron count and PCG64 state check guard against mismatched streams. Memory grows with the actual boundary band and the fixed chunk size. At cutoff $24/\sqrt m$, each normalized Gaussian margin has probability at most $24/\sqrt m$ of entering the band. The expected number of near pairs is at most $36\sqrt m$ by the three-node union bound. Runtime includes two full sequential scans.

Raw-array checks covered widths 131,072, 131,206 and 8,388,608, an uneven logical-block partition, varying chunk sizes and an offset of 1,111 initial triples. Both targets and both rates were exercised. The population means, radial totals and all twelve shell sums matched exactly in these checks. The largest absolute differences in the linear, quadratic and microscopic controls were $1.57\times10^{-15}$, $1.37\times10^{-18}$ and $6.67\times10^{-15}$. The largest difference in the final coefficient-scale adjusted observation was $4.53\times10^{-12}$. [Raw-array comparisons](../results-next/n3_step_stream_check.csv)

For a width-$4m$ parent and four width-$m$ children, use the same seed for all five. Child $j=0,1,2,3$ takes `--offset-pairs` equal to $jm/2$, since only $m/2$ independent triples initialize a mirrored width-$m$ network. The normal generator uses rejection internally. The runner consumes the requested number of triples, saves their terminal generator state, and uses that state as its starting point in both data passes. The four children then partition the parent's actual independent triples exactly.

Run the commands from the `experiments/` directory.

```sh
export OPENBLAS_NUM_THREADS=1
g++ -std=c++17 -O3 -fPIC -shared n3_step_stream.cpp -o /tmp/n3_step_stream.so
python n3_step_stream_check.py --library /tmp/n3_step_stream.so --output results-next/n3_step_stream_check.csv
python n3_step_stream.py --library /tmp/n3_step_stream.so --output results-next/n3_step_stream_benchmark.csv --widths 536870912 --start-seed 0 --seeds 1 --workers 1 --step .00390625
```
