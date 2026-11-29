# Reproducing the calibration diagnostics and Gaussian bridge

The preceding release's baseline is commit `5d52bdc`. Its 162-file numerical archive is retained under `results/` and the original reference filenames. The new calculations use `results-next/`. The pinned scientific predecessor is the Git checkout named by `CIRCLE_PREDECESSOR`. In the original workspace its path from `experiments/` is `../../white-box-undetectable-structure/release/layer-rate-bias/`. Its `layer-rates/` directory supplies the original solver and trajectory tables, and its `formal/` directory contains the CircleFlow, CircleSpectrum and CircleEscape proofs. The pinned revision is `5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895`. Use the scientific Python, CPU PyTorch and C++17 setup from the first reproduction guide. The next-phase computations use CPU workers and single-threaded BLAS. [Baseline environment and original studies](REPRODUCE.md)

## Verification

The completed edition contains 83 next-phase files, including the independent 2B calibration, 512-family historical-control experiment, prospective forecast checks and final figure. The SHA-256 of `archive-next.sha256` is `3b118f26ed3ac31888485f58b0bb8990cddcc9de037caec41f082aa8526ab7f4`.

```sh
sha256sum -c archive-next.sha256
```

The historical 537M checkpoint is preserved at commit `c6c8728`, including its 66-file inventory with SHA-256 `8fc1e8390648c4f5deb7abfc898363fc7dfeecb8431ee138007fd12905d6d949`. From a checkout of that commit, `python verify_next.py --checkpoint` verifies its complete design and file hashes.

Run the numerical commands from `experiments/`. Set `release` to the pinned predecessor checkout at commit `5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895`. The default verifiers check the released bytes. After regenerating outputs elsewhere, use `--replication` to check numerical design and identities while allowing different floating-point rounding, PNG bytes and measured runtime fields. [Checkout and predecessor setup](REPRODUCE.md#obtain-the-release-and-predecessor)

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export MPLBACKEND=Agg
python verify_archive.py --release "$release" --solvers
python verify_next.py --release "$release" --solvers
```

The original solver suite checks the training, covariance, continuum and projection calculations. The new suite compiles the Heun gradient, streamed-parameter, event, origin-continuation, Gaussian first-contact and prescribed critical-tail solvers in a temporary directory. It also checks the empirical kernel controls and the frozen-tangent alias projection. The next-phase verifier accepts individual sections via `--section`. Its full run requires the complete set of registered numerical files.

The Heun flow saves the tight snapshot when its RMS first falls below the tight threshold or the registered time cap of 1027 is reached. Each row carries its actual time, three grid errors and RMS.

The formal checker uses the same predecessor revision. Set `CIRCLE_PREDECESSOR` to the absolute path of that checkout and run `python3 formal/verify.py --workers 4 --report /tmp/circle-separation-replay` from the research repository root. This rebuilds the local and predecessor proof sources in a temporary directory and validates their exported proofs with both Lean kernel checkers. [Formal build instructions and dependencies](../formal/README.md)

## Regeneration

Create a fresh working copy that includes the preceding archive but excludes new data. Keep the environment active and set `release` before changing directories. Several numerical producers require that their output file be absent.

```sh
work=$(mktemp -d)
git -C .. archive HEAD:experiments | tar --exclude='results-next' -x -C "$work"
cd "$work"
mkdir results-next
export MPLCONFIGDIR="$work/mpl"
g++ -O3 -std=c++17 -shared -fPIC relu_flow.cpp -o "$work/relu.so"
g++ -O3 -std=c++17 -shared -fPIC n3_step_solver.cpp -o "$work/step.so"
g++ -O3 -std=c++17 -shared -fPIC n3_step_stream.cpp -o "$work/stream.so"
g++ -O3 -std=c++17 -shared -fPIC n3_event.cpp -o "$work/event.so"
g++ -O3 -std=c++17 -shared -fPIC nonlinear_particles.cpp -o "$work/particles.so"
g++ -O3 -std=c++17 -shared -fPIC gaussian_bridge.cpp -o "$work/bridge.so"
```

### Predecessor replay and Gaussian initialization

`replay_predecessor.py` checks the pinned digests of the C++, four Python files and paired control tape, independently compiles the original grouped solver, regenerates 3,216 matched-width records, 90 refinement records, 640 control records and all four statistical tables, runs the predecessor's dense-step checks and compares all seven CSVs byte-for-byte. Its numerical simulator ran with NumPy 2.5.2, GCC 13.3.0 and Python 3.12.3 in this release.

```sh
python replay_predecessor.py --release "$release" --output results-next/predecessor-replay.csv
python gaussian_bridge.py --library "$work/bridge.so" --output results-next/gaussian-bridge.csv --workers 6
python gaussian_bridge.py --library "$work/bridge.so" --output results-next/gaussian-bridge-refined.csv --levels 8 --scrambles 4 --step .00875 --workers 3
python gaussian_bridge_training.py --library "$work/relu.so" --transport-library "$work/bridge.so" --output results-next/gaussian-bridge-contacts.csv --workers 4
python gaussian_bridge_summary.py
```

### Shared-seed Heun and event comparisons

```sh
python n3_step_check.py --library "$work/step.so" --reference "$work/relu.so" --output results-next/n3_step_check.csv
python boundary_transport_precision.py --library "$work/relu.so" --output results-next/n3_step_reference.csv --grids 3 --widths 131072 --start-seed 24 --seeds 3 --workers 2 --step .00390625
python n3_step.py --library "$work/step.so" --output results-next/n3_step_ladder.csv --workers 4
python n3_step.py --library "$work/step.so" --output results-next/n3_step_substeps.csv --widths 8388608 33554432 --start-seed 24 --seeds 3 --workers 2 --steps .001953125 .0009765625 --targets '1+cos'
python n3_step_summary.py
python n3_step_substep_summary.py
python n3_event.py --library "$work/event.so" --output results-next/n3_event_finite.csv --widths 131072 524288 8388608 33554432 --seeds 24 25 26 --steps .125 .0625 .03125 --workers 3
python n3_event.py --library "$work/event.so" --output results-next/n3_event_fine.csv --widths 131072 8388608 33554432 --seeds 24 --steps .015625 .0078125 --workers 2
python n3_event.py --library "$work/event.so" --output results-next/n3_event_holdout.csv --widths 8388608 33554432 --seeds 27 28 29 30 31 32 33 34 35 --steps .03125 --workers 3
python n3_event_summary.py
python n3_event_holdout.py
python n3_event_audit.py --library "$work/event.so" --output results-next/n3_event_audit.csv --workers 3
python n3_event_multiface.py --library "$work/event.so" --output results-next/n3_event_multiface.csv --workers 3
python n3_event_audit_summary.py
```

### Independent width families, physical readout and extrapolation

```sh
python n3_radial_log.py
python n3_log_check.py
python n3_log_shell.py --library "$work/particles.so"
python n3_step.py --library "$work/step.so" --output results-next/n3-width-independent.csv --widths 131072 524288 2097152 8388608 33554432 --start-seed 36 --seeds 64 --steps .0078125 --targets '1+cos'
python n3_width_models.py
python n3_step.py --library "$work/step.so" --output results-next/n3-curvature-independent.csv --widths 32768 131072 524288 2097152 8388608 --start-seed 1000 --seeds 256 --steps .0078125 --targets '1+cos'
python n3_step.py --library "$work/step.so" --output results-next/n3-curvature-step-extension.csv --widths 32768 --steps .015625 .0078125 .00390625 --start-seed 24 --seeds 12 --targets '1+cos'
python n3_curvature.py
python n3_step.py --library "$work/step.so" --output results-next/n3-width-holdout.csv --widths 8388608 33554432 134217728 --start-seed 100 --seeds 32 --steps .0078125 --targets '1+cos'
python n3_event.py --library "$work/event.so" --output results-next/n3-width-holdout-event.csv --widths 33554432 134217728 --seeds 100 101 102 103 104 105 --steps .03125 --workers 3
python n3_step_stream_check.py --library "$work/stream.so" --output results-next/n3_step_stream_check.csv
python n3_step_stream.py --library "$work/stream.so" --output results-next/n3_step_stream_benchmark.csv --widths 536870912 --start-seed 0 --seeds 1 --step .00390625 --targets '1+cos'
python n3_step_stream.py --library "$work/stream.so" --output results-next/n3-width-537m.csv --widths 33554432 134217728 536870912 --start-seed 132 --seeds 64 --workers 10 --step .00390625 --targets '1+cos'
g++ -O3 -std=c++17 -fPIC -shared n3-feedback-controls.cpp -o "$work/feedback.so"
python n3-feedback-controls.py --library "$work/feedback.so" --check
python n3-feedback-controls.py --library "$work/feedback.so"
python n3-feedback-controls-analysis.py
python n3_event.py --library "$work/event.so" --output results-next/n3-width-537m-event.csv --widths 33554432 134217728 536870912 --seeds 132 133 134 135 136 137 --steps .03125 --workers 3
python n3_step_stream.py --library "$work/stream.so" --output results-next/n3-width-2b.csv --widths 134217728 536870912 2147483648 --start-seed 196 --seeds 64 --step .00390625 --targets '1+cos'
python n3_validation.py --stage forecast
python n3_validation.py --stage 134m
python n3_validation.py --stage 537m
python n3_joint_inference.py
python n3_gap_decomposition.py
python n3_billion_validation.py --stage forecast
python n3_2b_refinement.py --library "$work/stream.so" --workers 4
g++ -std=c++17 -O3 -shared -fPIC -DN3_REFERENCE_REDUCTIONS n3_step_stream.cpp -o "$work/reference-sums.so"
python n3_step_stream.py --library "$work/reference-sums.so" --output results-next/n3-width-2b-reductions.csv --widths 2147483648 --start-seed 196 --seeds 2 --step .00390625 --targets '1+cos' --chunk 32749 --reference-sums
python n3_2b_check.py --library "$work/stream.so"
python n3_endpoint_bound.py
python n3_billion_validation.py --stage validate
python n3_gate_interval.py
python n3_joint_inference.py --stage validate-2b
python n3_step_stream.py --library "$work/stream.so" --output results-next/n3-historical-precision.csv --widths 8388608 33554432 --targets '1+cos' --start-seed 2000 --seeds 512 --step .0078125 --workers 8
python n3_historical_precision.py --directory results-next
python n3_precision_figure.py --require-final
```

### Critical-scale reduced models

```sh
python threshold-necessity.py
python threshold-prescribed.py
g++ -O3 -std=c++17 -shared -fPIC critical-tail-audit.cpp -o "$work/critical-tail.so"
python critical-tail-audit-check.py --library "$work/critical-tail.so"
python critical-tail-audit.py --library "$work/critical-tail.so"
python critical-tail-audit.py --library "$work/critical-tail.so" --grids 5 11 21 --seeds 4 --step .0625 --output results-next/critical-tail-audit-refined.csv
python critical-tail-audit-summary.py
python verify_next.py --replication --release "$release"
```
