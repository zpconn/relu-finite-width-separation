# Reading the Lean proofs

The paper states three theorems about a signed expectation under mirrored Gaussian initialization. The [statement audit](../paper/statement-audit.md) pairs each hypothesis and conclusion with its Lean declaration. The [first-principles guide](from-first-principles.md) introduces the experiment.

## Identify the quantity and the order of limits

Lean writes total width as $2L$. Its seed consists of $L$ independent Gaussian triples. The readout sign is reversed inside each mirror pair. The same seed supplies both rate copies. In the smooth development, `rate false` and `rate true` denote $1/2$ and $2$ respectively. `paired` takes slow minus fast and multiplies by $N^2$. `shortfall` subtracts the expected paired observation from the population reference. `some T` denotes a finite observation time and `none` denotes the endpoint. The finite-time reference is evaluated at $T$. [Physical observables](../formal/SmoothBias.lean#L28) · [Kernel reference at time or endpoint](../formal/SmoothPopulationSlope.lean#L208)

In `mixed_endpoint` and `constant_endpoint`, `Tendsto … atTop (𝓝 k)` means that the indicated function of the integer pair count approaches $k$ as $L\to\infty$. The grid size is fixed outside that limit. `Selection` requires both rates to use measurable physical Clarke trajectories. The conclusion applies to every such choice, including different choices at different widths. The large-grid statements subsequently vary the coefficient's grid index. [Selection and measurability](../formal/ReLUClarkeExperiment.lean) · [Two finite-network limit statements](../formal/HeadlineReLUComplete.lean#L23)

## Theorem 1. When mirroring leaves an inverse-width bias

Start with `finiteTimeLaw`, `conditionalEndpointLaw` and `unconditionalEndpointLaw`. Their quantifiers distinguish the bounds. The unconditional finite-time law covers every positive pair count and deterministic observation times through an exponential in total width. The conditional endpoint law supplies one event for both rates, eventually in width. Every draw on it converges and interpolates. The unconditional frozen endpoint law integrates over every draw. [Three laws](../formal/HeadlineSmooth.lean#L122) · [Smooth and frozen conclusions](../formal/HeadlineSmooth.lean#L183)

For the cancellation, follow the change of each pair's kernel contribution under the shared residual. The bounded-neuron argument maintains a positive lower eigenvalue along training. `comparison_on_trainsOn` compares the moving readout with its own sampled initial-kernel prediction. The remaining expectation uses the centered linear term in a Taylor expansion about the population kernel. [Mirror pair](../formal/MirrorParity.lean) · [Gap continuation](../formal/SmoothBootstrap.lean) · [Same-seed comparison](../formal/SmoothGoodDynamics.lean#L290) · [Static averaging](../formal/SmoothStaticTaylor.lean#L564)

Two endpoint statements explain the restrictions. The all-path polynomial length bound for live and globally frozen ReLU controls the exceptional seeds for those models. `sharpness` constructs a smooth activation for which the positive part of the *paired* endpoint contrast has infinite integral on a measurable set of interpolating seeds. Thus the choice of conditioning event affects integrability. [Length and physical endpoints](../formal/StrataEndpoint.lean#L388) · [Smooth counterexample](../formal/HeadlineSmooth.lean#L217)

## Theorem 2. How the scalar calculation reaches a trained network

Work backward from `coupled_law`, which assembles the results. The grid projections and angular readout produce a time integral measuring departure from the sampled initial-kernel evolution. On a common high-probability event, first-order changes cancel in mirrored pairs away from the grid faces. Neurons near two different faces have only second-order weight in expectation. The remaining signed contribution can be expressed using each neuron's actual gates on its one nearby face. [Endpoint assembly](../formal/HeadlineReLUComplete.lean#L19) · [Moving readout identity](../formal/ReLUProjectedDrift.lean) · [Gate scores](../formal/ReLUProjectedScores.lean#L138)

The rescaled normal motion near one face obeys a scalar differential inclusion. Integrating its gate moments gives the correction. One additional argument is needed for the slow three-node mixed target. Random fluctuations resolve a simultaneous release in the deterministic scalar problem. The proof bounds the probability of a near-tie and identifies the same limiting absolute normal position for either outgoing side. An all-seed endpoint moment bound permits removal of the exceptional draws. [Physical face primitive](../formal/ReLUFacePrimitive.lean) · [Three-node release event](../formal/HeadlineReLUComplete.lean#L58) · [Endpoint control](../formal/ReLUEndpointAssembly.lean)

## Theorem 3. Why the targets have different coefficients

`pure_sliding` identifies the constant target's first and second gate-moment changes at almost every positive time for every allowed oriented scalar family. The first vanishes, while the second is strictly negative. The closed one-rate formula gives a finite, positive large-grid limit for the paired constant-target coefficient. For the mixed target the face coefficient grows linearly in the sequential large-grid limit. `coefficient_limits` collects positivity and the two certified enclosures. These decimal enclosures concern the large-grid quantities. The measured three-node calibration has a separate sampling and extrapolation analysis. [Gate moments and coefficient laws](../formal/HeadlineReLU.lean#L165) · [Constant-target formula](../formal/KappaConstLimit.lean#L29) · [Mixed-limit enclosure](../formal/KappaPositive.lean#L102) · [Finite-width measurements](../paper/empirical-study.md)

## Inspect or reproduce the verification

Both independent checkers accepted the same exported proof stream. The final receipt gives the proof-source revision, the stream's SHA-256, dependency revisions and declaration counts. The TSV lists the individual declarations and their axioms. Search it for a fully qualified name from the project root.

```sh
rg -F 'CircleFiniteWidth.HeadlineReLU.coupled_law' formal/verification-1b/declarations.tsv
```

The earlier smooth-law and scalar-coefficient receipts document intermediate stages. The final receipt covers all three paper theorems, their imported proofs and the fixed predecessor revision. To repeat the checks, use the toolchain and clean replay command in the formal README. [Final receipt](../formal/verification-1b/receipt.json) · [Declaration inventory](../formal/verification-1b/declarations.tsv) · [Build and replay](../formal/README.md)
