# Reproducing the circle-grid study

## Obtain the release and predecessor

The current study is in the private `zpconn/circle-finite-width-separation` repository. Its default branch is `main`. Use Git credentials with read access to that repository. The scientific predecessor is the public `zpconn/layer-rate-bias` repository. The following setup checks out the pinned predecessor and defines its absolute path for both numerical and Lean verifiers.

```sh
study_root=$(mktemp -d)
git clone https://github.com/zpconn/circle-finite-width-separation.git "$study_root/circle-finite-width-separation"
git clone https://github.com/zpconn/layer-rate-bias.git "$study_root/layer-rate-bias"
release="$study_root/layer-rate-bias"
git -C "$release" checkout --detach 5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895
export CIRCLE_PREDECESSOR="$release"
cd "$study_root/circle-finite-width-separation/experiments"
git rev-parse HEAD
```

For the original shared workspace, use `release=$(realpath ../../white-box-undetectable-structure/release/layer-rate-bias)` in `experiments/`, and export `CIRCLE_PREDECESSOR="$release"`. The pinned checkout contains both `$release/layer-rates/width-runs.csv` and `$release/formal/lean-toolchain`. Record the current study commit printed by `git rev-parse HEAD` when reporting a replay.

## Reproduce the paper

The release bundles an offline HTML edition, a printable PDF, the source-line audit for Theorems 1–3 and the complete dual-kernel receipt. With the pinned Lean dependencies and scientific Python environment installed, the following commands rebuild the proof export in a fresh directory and verify both numerical archives with independent solvers.

```sh
python3 ../formal/verify.py --predecessor "$release" --workers 4 --report /tmp/circle-separation-replay
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 verify_archive.py --release "$release" --solvers
python3 verify_next.py --release "$release" --solvers
```

The receipt records the exact Lean and dependency revisions and tool hashes. Compare the proof export SHA-256 and per-source digests with the released receipt. The numerical guides also explain how to regenerate the seven predecessor CSVs from the original executable inputs and reconstruct the three-node width and step extrapolations. The 155-page companion edition is available on Git branch `archive/companion-extensions`. [Formal replay](../formal/README.md) · [Paper and figures](../paper/README.md) · [Independent numerical replay](REPRODUCE-next.md)

## Inspect the released archive

Run the numerical commands from `experiments/`. The first command needs Python's standard library. It checks the requested widths, grids, seeds, targets, activation parameters, learning rates and refinements. It recomputes paired contrasts, checks matched initializations, verifies selected cell estimates against the seed data and compares the stored numerical artifacts with their SHA-256 inventory. The inventory covers every result CSV, NPZ, PNG and the separately archived reference and legacy tables. The full audit rejects a new result CSV until its design or summary has been checked. A valid inventory establishes byte identity to this archive. The semantic checks and independent solver comparisons test different properties of those bytes.

```sh
python3 verify_archive.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify_archive.py --solvers
```

The solver command compiles the training and boundary-transport C++ solvers in a temporary directory and compares their parameter updates with direct ungrouped implementations. It checks the NPZ snapshot shapes and finite values and runs the angular/radial quadrature checks, explicit empirical-Jacobian solves and sign enumeration. It requires a C++17 compiler, NumPy, SciPy and CPU-capable PyTorch. A single phase can be inspected with `--phase 1A` through `--phase 1E`, or with `--phase 2` for the boundary-model and transfer calculations. Scientific claims about asymptotic behavior require evidence beyond these numerical checks.

## Regenerate in a fresh directory

Use a separate copy of the code with an empty `results` directory. Some producers open raw files exclusively and others overwrite their specified path. With the pinned `release` variable set above, the following setup copies the research code and creates its output tree.

```sh
study=$(mktemp -d)
mkdir -p "$study/followup"
git -C .. archive HEAD:experiments | tar --exclude='results' -x -C "$study/followup"
cd "$study/followup"
mkdir -p results/1c results/1d
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install numpy==2.5.2 scipy==1.18.1 torch==2.14.1 matplotlib==3.10.8 python-flint
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export MPLBACKEND=Agg MPLCONFIGDIR="$study/mpl"
device=cpu
```

The release verifier and byte-for-byte predecessor replay used Python 3.12.3, NumPy 2.5.2, SciPy 1.18.1, Matplotlib 3.10.8 and GCC 13.3.0 on x86-64 Linux. The main smooth runs used PyTorch 2.14.1+cu130 with CUDA 13.0. The independent-width 1E run used NumPy 2.5.3.

The CPU path supports every experiment. The smooth production sweep used double precision on an NVIDIA RTX 5090. With a compatible CUDA-enabled PyTorch installation, set `device=cuda` for those commands. The C++ solvers use CPU workers. Bootstrap indices and initialization seeds are fixed by the scripts. Different BLAS, math-library or toolchain versions can change low-order digits in regenerated records.

### References and shared kernels

```sh
python predecessor_audit.py "$release"
python kernel_reference.py --output kernel-reference.csv
python endpoint_check.py > results/endpoint-check.csv
g++ -O3 -std=c++17 -shared -fPIC frozen/frozen.cpp -o frozen/libfrozen.so
lib="$study/circle-flow.so"
g++ -O3 -std=c++17 -shared -fPIC relu_flow.cpp -o "$lib"
```

With a local checkout, `python3 verify_archive.py --release "$release"` also checks the exact input digest and recomputes all original-width Gaussian and matched-trajectory means from the source. The pinned release contains the 3,216 original live-gate ReLU pairs. `predecessor_audit.py` checks their SHA-256 digest and rebuilds the slope, local exponents and bootstrap comparisons. The release's `layer-rates/README.md` gives the separate command to retrain all 3,216 reference pairs.

### 1A · Frozen gates

```sh
python frozen/sweep.py
python frozen/sweep.py --seeds 8 --step .125 --output results/frozen-refinement.csv
python frozen/mirrored.py
python frozen/mirrored.py --seeds 8 --step .125 --output results/frozen-mirrored-refinement.csv
python frozen/mirror_control.py
```

The primary and held-out analyses below use same-seed static scores from 1C.

### 1B · Nonlinear activation flows

```sh
python activation_flow.py --device "$device" --seeds 2 --output results/activation-flow-smooth-pilot.csv
python activation_flow.py --device "$device" --seeds 30 --start-seed 2 --output results/activation-flow-smooth.csv
python activation_flow_batch.py --device cpu --widths 512 8192 --activation gelu,0 softplus,2 relu2,0 --start-seed 0 --stop-seed 2 --output results/activation-flow-batch-cpu-check.csv
python activation_flow_batch.py --device "$device" --batch-through 524288 --grids 7 --widths 524288 --activation softplus,2 gelu,0 --start-seed 0 --stop-seed 2 --output results/activation-flow-batch-check.csv
python activation_flow_batch.py --device "$device" --batch 8 --output results/activation-flow-smooth-extension.csv
python activation_flow_batch.py --device "$device" --reverse-readout --activation softplus,2 --batch 8 --start-seed 0 --output results/activation-flow-softplus2-readout-reversed.csv
python activation_flow.py --device "$device" --widths 512 8192 524288 --step .0625 --growth .0625 --output results/activation-flow-step-refinement.csv
python activation_flow_check.py --pilot results/activation-flow-smooth-pilot.csv --output results/activation-flow-dop853.csv
python activation_flow.py --device "$device" --activation softplus,2 gelu,0 --widths 524288 --grids 3 5 7 --seeds 2 --tol 5e-13 --output results/activation-flow-tolerance-check.csv
python activation_flow_report.py --production results/activation-flow-smooth-pilot.csv results/activation-flow-smooth.csv results/activation-flow-smooth-extension.csv --refinement results/activation-flow-step-refinement.csv --output-dir results
python activation_flow.py --activation softplus,20 --widths 64 128 256 384 --seeds 32 --output results/activation-flow-crossover.csv
python activation_flow.py --activation softplus,20 --widths 64 128 256 384 512 2048 --start-seed 32 --seeds 224 --output results/activation-flow-crossover-extra.csv
python activation_flow_crossover.py anchor --output results/activation-flow-crossover-anchors.csv
python activation_flow_crossover.py summary results/activation-flow-crossover.csv results/activation-flow-crossover-extra.csv results/activation-flow-smooth-pilot.csv results/activation-flow-smooth.csv --anchor results/activation-flow-crossover-anchors.csv --output results/activation-flow-crossover-summary.csv
python activation_flow.py --device "$device" --mirrored --tol 5e-13 --seeds 8 --output results/activation-flow-mirrored.csv
python activation_flow_mirror_summary.py
python activation_flow_batch.py --device "$device" --mirrored --series softplus,2,5 softplus,5,5 gelu,0,5 gelu,0,7 --batch 8 --start-seed 8 --stop-seed 96 --output results/activation-flow-mirrored-holdout.csv
python activation_flow.py --device "$device" --mirrored --series softplus,2,5 softplus,5,5 gelu,0,5 gelu,0,7 --widths 524288 --start-seed 8 --seeds 1 --step .0625 --growth .0625 --tol 5e-13 --output results/activation-flow-mirrored-refinement.csv
python leaky.py --library "$lib" --output results/leaky.csv --workers 5
python leaky.py --library "$lib" --output results/leaky-refinement.csv --workers 4 --step .125 --limit-seeds 3
python leaky_refinement.py --main results/leaky.csv --refined results/leaky-refinement.csv --output results/leaky-step-check.csv
python leaky_summary.py --input results/leaky.csv --predecessor-runs "$release/layer-rates/width-runs.csv" --output-dir results
```

### 1C · Static kernels and the combined slope analyses

```sh
python static_ntk.py
python static_ntk.py --quadratic
python static_activation.py --seeds 32 --workers 3
python static_activation.py --mirrored-smooth --seeds 96 --workers 3
python static_mirror_summary.py
python static_mirror_prefactor.py
python static_mirror_summary.py --prefactors results/static-mirror-smooth-prefactors.csv --prefix results/static-mirror-smooth-exact
python static_mirror_holdout.py
python frozen/smooth_quadrature.py --rules coarse --output results/smooth-quadrature-coarse.csv
python frozen/smooth_quadrature.py --rules medium --output results/smooth-quadrature-medium.csv
python frozen/smooth_quadrature.py --rules fine --widths 131072 --output results/smooth-quadrature-fine.csv
python frozen/smooth_quadrature.py --rules fine --widths 131072 --step .125 --output results/smooth-quadrature-refined.csv
python frozen/smooth_quadrature.py --rules higher highest --activation softplus,5 --step .125 --widths 131072 --output results/smooth-quadrature-sharper.csv
python frozen/smooth_quadrature.py --rules fine --activation softplus,2 gelu,0 --step .125 --widths 524288 --output results/smooth-quadrature-largest.csv
python frozen/smooth_quadrature.py --rules higher --activation softplus,5 --step .125 --widths 524288 --output results/smooth-quadrature-largest5.csv
python frozen/smooth_quad_summary.py
python control_sweep.py --seeds 64 --workers 5 --output results/activation-static-control.csv
python frozen/analyze.py --release "$release"
python frozen/models.py
python frozen/extra.py
python frozen/extra_summary.py
python frozen/plot.py
python activation_inference.py results/activation-flow-smooth-pilot.csv results/activation-flow-smooth.csv results/activation-flow-smooth-extension.csv results/leaky.csv --second-order results/1c/static_activation.csv --prefix results/activation
python activation_family.py results/activation-flow-smooth-pilot.csv results/activation-flow-smooth.csv results/activation-flow-smooth-extension.csv results/leaky.csv --output results/activation-family.csv
python activation_family.py results/activation-flow-mirrored.csv --anchors results/1c/static_mirror_smooth.csv --mirrored-prefactors results/static-mirror-smooth-prefactors.csv --output results/activation-family-mirrored-initial.csv
python activation_family.py results/activation-flow-mirrored.csv results/activation-flow-mirrored-holdout.csv --anchors results/1c/static_mirror_smooth.csv --mirrored-prefactors results/static-mirror-smooth-prefactors.csv --output results/activation-family-mirrored.csv
python activation_inference.py results/activation-flow-smooth-pilot.csv results/activation-flow-smooth.csv results/activation-flow-smooth-extension.csv results/leaky.csv --second-order results/1c/static_activation.csv --endpoint H --prefix results/activation-H
```

### 1D · Antisymmetric ReLU and both targets

```sh
python antisymmetric.py --library "$lib" --output results/1d/antisymmetric_runs.csv --workers 8
python antisymmetric_control.py results/1d/antisymmetric_control.csv
python antisymmetric_summary.py results/1d/antisymmetric_runs.csv results/1d
python antisymmetric_contacts.py --library "$lib" --output results/1d/antisymmetric_contacts.csv
python frozen/mirrored_summary.py
python initialization_comparison.py --release "$release"
python antisymmetric_sliding.py --library "$lib" --output results/1d/antisymmetric_sliding.csv --workers 8 --seeds 8 --steps .25 .0625 .015625
python kernel_drift.py --library "$lib"
python kernel_drift.py --library "$lib" --seeds 4 --step .0625 --widths 512 524288 --workers 2 --output results/kernel_drift_refined
```

### 1E · Independent-width refinement and final comparison

```sh
python refinement.py --library "$lib" --workers 5 --output results/refinement-runs.csv
python refinement_static.py results/refinement-static.csv
python refinement_summary.py results/refinement-runs.csv results/refinement-summary.csv
python refinement_summary.py results/refinement-runs.csv results/refinement-controlled.csv --static results/refinement-static.csv
python refinement_summary.py "$release/layer-rates/width-runs.csv" refinement_legacy_summary.csv --legacy
python refinement_summary.py "$release/layer-rates/width-runs.csv" refinement_legacy_controlled.csv --legacy --static results/1c/static.csv
```

### Smooth Gaussian transfer and mirrored flow checks

```sh
python gaussian_transfer_static.py --seeds 1024 --workers 5
python gaussian_transfer.py
python gaussian_transfer.py --reversed
python gaussian_transfer_comparison.py
python gaussian_transfer_comparison.py --reversed
python gaussian_transfer_check.py
python smooth_theorem_check.py
python proof_audit_check.py
```

### Mirrored ReLU boundary model and finite-network comparisons

```sh
python boundary_transport.py --output results/boundary_transport.csv
python boundary_transport_multimode.py --output results/boundary_transport_multimode.csv
python boundary_transport_compare.py
python kink_projection.py
python boundary_transport_check.py
python kink_projection_check.py
python boundary_transport_targets.py --library "$lib" --output results/boundary_transport_targets.csv --summary results/boundary_transport_target_comparison.csv
python boundary_transport_targets.py --library "$lib" --targets second_harmonic --grids 5 7 --widths 524288 --step .0625 --seeds 96 --output results/boundary_transport_target_refinement.csv --summary results/boundary_transport_target_refinement_summary.csv
python boundary_control_check.py
python boundary_transport_precision.py --library "$lib" --widths 524288 2097152 --seeds 12 --step .0625 --output results/boundary_transport_precision_pilot.csv
python boundary_transport_precision.py --library "$lib" --grids 3 --widths 2097152 8388608 --seeds 24 --workers 6 --step .015625 --output results/boundary_transport_precision_refined.csv
python boundary_transport_precision.py --library "$lib" --grids 3 --widths 524288 --seeds 24 --workers 2 --step .015625 --output results/boundary_transport_precision_refined_small.csv
python boundary_transport_precision.py --library "$lib" --grids 3 --widths 8388608 --seeds 1 --step .03125 --output results/boundary_transport_precision_8m_benchmark.csv
python boundary_transport_precision.py --library "$lib" --grids 3 --widths 33554432 --seeds 1 --step .015625 --output results/boundary_transport_precision_32m_benchmark.csv
python boundary_transport_precision.py --library "$lib" --grids 3 --widths 8388608 33554432 --start-seed 24 --seeds 12 --workers 4 --step .015625 --output results/boundary_transport_precision_holdout.csv
python boundary_transport_precision.py --library "$lib" --grids 3 --widths 8388608 --start-seed 24 --seeds 6 --workers 2 --step .00390625 --output results/boundary_transport_precision_holdout_fine.csv
python boundary_transport_precision_summary.py
python boundary_transport_holdout.py
python nonlinear_constant.py --output results/nonlinear-constant.csv
python nonlinear_constant.py --epsilon 1e-5 2.5e-6 6.25e-7 --orders 24 48 --output results/nonlinear-constant-fine.csv
particles="$study/nonlinear-particles.so"
g++ -O3 -std=c++17 -fPIC -shared nonlinear_particles.cpp -o "$particles"
python nonlinear_particles_check.py --library "$particles"
python nonlinear_particles.py --library "$particles" --target cos --epsilon 1e-4 1e-5 2.5e-6 --theta 6 --band 6 --bulk 6 --cutoff 16 --step .25 --growth .03 --output results/nonlinear-cos-pilot.csv
python nonlinear_particles.py --library "$particles" --target cos --epsilon 1e-5 --theta 8 --band 12 --bulk 8 --cutoff 10 --step .125 --growth .015 --output results/nonlinear-cos-refined.csv
python nonlinear_particles.py --library "$particles" --target cos --epsilon 2.5e-6 --theta 8 --band 24 --bulk 8 --cutoff 10 --step .125 --growth .015 --output results/nonlinear-cos-space.csv
python nonlinear_particles.py --library "$particles" --target cos --epsilon 2.5e-6 --theta 8 --band 24 --bulk 8 --cutoff 10 --step .0625 --growth .0075 --output results/nonlinear-cos-time.csv
python nonlinear_particles.py --library "$particles" --target cos --epsilon 1e-5 6.25e-7 --theta 8 --band 24 --bulk 8 --cutoff 10 --step .125 --growth .015 --output results/nonlinear-cos-epsilon.csv
python nonlinear_particles.py --library "$particles" --target cos --epsilon 2.5e-6 --theta 12 --band 48 --bulk 10 --cutoff 10 --step .125 --growth .015 --output results/nonlinear-cos-angular.csv
python nonlinear_particles.py --library "$particles" --target cos --epsilon 2.5e-6 --theta 8 --band 24 --bulk 8 --cutoff 5 --step .125 --growth .015 --output results/nonlinear-cos-cutoff.csv
python nonlinear_particles.py --library "$particles" --target cos --epsilon 2.5e-6 6.25e-7 --theta 12 --band 64 --bulk 10 --cutoff 6 --step .0625 --growth .0075 --output results/nonlinear-cos-fine.csv
python nonlinear_particles.py --library "$particles" --target cos --grids 5 7 9 11 --epsilon 1e-5 --theta 4 --band 6 --bulk 6 --cutoff 16 --step .25 --growth .03 --output results/nonlinear-cos-grid-pilot.csv
python nonlinear_particles.py --library "$particles" --target cos --grids 5 7 9 11 --epsilon 2.5e-6 --theta 8 --band 16 --bulk 8 --cutoff 10 --step .2 --growth .025 --output results/nonlinear-cos-grid-refined.csv
python nonlinear_particles.py --library "$particles" --target constant --epsilon 1e-5 --theta 8 --band 8 --bulk 6 --cutoff 16 --step .125 --growth .02 --output results/nonlinear-coupled-constant.csv
python nonlinear_continuum_summary.py
python threshold-critical.py --library "$lib" --output results/threshold-critical.csv
python threshold-critical.py --library "$lib" --grids 5 15 21 --ratios 2 32 --seeds 4 --step .0625 --output results/threshold-critical-refined.csv
python threshold-critical-control.py
python threshold-critical-summary.py
python threshold-critical-gates.py --library "$lib"
python large_n.py
python large_n_certificate.py
python large_n_small_faces.py
```

The interval certificate scripts use Arb via `python-flint`. The finite-grid comparison and large-grid limit concern the mirrored one-face model. [Model and hypotheses](notes/large_n.md)

### Gaussian ReLU boundary model and original Table 5 comparison

```sh
gl="$study/gaussian-kink.so"
g++ -O3 -std=c++17 -fPIC -shared gaussian_kink.cpp -o "$gl"
python gaussian_kink.py --library "$gl" --log-size 8 --repeats 16 --h .035 --workers 6 --output results/gaussian-kink-iid.csv
python gaussian_kink.py --library "$gl" --log-size 12 --levels 8 10 12 --repeats 16 --h .0175 --workers 6 --output results/gaussian-kink-iid-refined.csv
python gaussian_kink.py --library "$gl" --log-size 8 --repeats 4 --h .00875 --workers 4 --output results/gaussian-kink-time-check.csv
python gaussian_kink.py --library "$gl" --log-size 8 --repeats 4 --h .00875 --tail 48 --workers 4 --output results/gaussian-kink-tail-check.csv
python gaussian_kink_check.py --library "$gl" --output results/gaussian-kink-faces.csv
python gaussian_kink_summary.py --release "$release"
python gaussian_kink_matched.py --library "$gl" --release "$release" --workers 6
python publication_figure.py
python verify_archive.py --release "$release" --replication --solvers
```

The last command runs the semantic and independent numerical checks on regenerated files while allowing machine-dependent bytes. The release manifest stays available for an exact comparison.
