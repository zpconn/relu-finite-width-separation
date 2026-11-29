# Circle-grid experiments

The experiments train two networks from the same seed on an odd grid of circle points, changing the hidden learning rate from one half to two. The readout is the mean prediction over the whole circle. The archive includes the raw trajectories, tangent-kernel references, signed estimates and uncertainty calculations used in the paper. [Empirical study](../paper/empirical-study.md) · [Numerical methods](../paper/numerical-appendix.md)

| Experiment | Measurements and analysis |
| --- | --- |
| Mirrored activation comparison | [Frozen and moving gates](results/frozen-mirrored-trends.csv), [smooth and continuously differentiable activations](results/activation-family-mirrored.csv), [LeakyReLU with ordinary Gaussian seeds](results/leaky-trends.csv) |
| Three-node ReLU coefficient | [Independent face integrals](results/kink_projection.csv), [64-family runs through 2,147,483,648 neurons](results-next/n3-width-2b.csv), [direct and extrapolated coefficients](results-next/n3-2b-calibration.csv), [registered interval calculation](results-next/n3-2b-gate.csv) |
| Ordinary Gaussian initialization | [Signed Softplus-2 estimates](results/gaussian-paired-cells.csv), [Gaussian and mirrored ReLU at matched widths](results/initialization-comparison.csv), [same-seed face predictions](results/gaussian-kink-matched-summary.csv) |

## Verify the release

Run these commands in `experiments/`. The two checksum inventories cover 245 numerical artifacts. The Python checks also verify experimental designs, reconstruct reported contrasts and compare the solvers with independent calculations. Set `CIRCLE_PREDECESSOR` to the absolute path of the pinned `layer-rate-bias` checkout. The setup guide gives the revision, package versions and compiler requirements. [Environment and checkout](REPRODUCE.md#obtain-the-release-and-predecessor)

```sh
sha256sum --check --quiet archive.sha256 archive-next.sha256
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 verify_archive.py --release "$CIRCLE_PREDECESSOR" --solvers
python3 verify_next.py --release "$CIRCLE_PREDECESSOR" --solvers
```

To retrain the predecessor networks, use a temporary output directory. The replay compares all seven regenerated CSVs byte for byte with the pinned release and records their digests.

```sh
replay_dir=$(mktemp -d)
python3 replay_predecessor.py --release "$CIRCLE_PREDECESSOR" --workers 8 --output "$replay_dir/receipt.csv"
cmp "$replay_dir/receipt.csv" results-next/predecessor-replay.csv
```

The [width-sweep guide](REPRODUCE.md#regenerate-in-a-fresh-directory) rebuilds the original 162-file archive. The [calibration guide](REPRODUCE-next.md#regeneration) rebuilds the subsequent 83 files, including time-step refinements and independent Gaussian checks. The [research notes](notes/) include the [original width study](notes/predecessor.md), [static controls](notes/static-method.md), [activation sweeps](notes/activation_flow.md), [mirrored ReLU measurements](notes/antisymmetric.md), [width refinements](notes/refinement.md), [Gaussian sign-pair analysis](notes/gaussian_transfer.md), [boundary transport](notes/boundary_transport.md) and [three-node calibration](notes/n3-calibration.md). The 155-page edition is preserved at [the companion checkpoint](https://github.com/zpconn/circle-finite-width-separation/tree/archive/companion-extensions).
