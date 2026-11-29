import Solution.Basic
import HeadlineSmooth
import HeadlineReLUComplete
import ReLUClarkeExperiment
import KappaConstLimit
import KappaPositive
import StrataEndpoint
import StrataEndpointAudit
import StrataFlowExistence
import MirrorParity
import ClarkeKink
import MixedTransport
import CounterexampleFlow

/-!
# Reproducible Axiom Audit

Run `python3 scripts/verify_challenge.py` from the repository root to verify:
1. `Challenge/Basic.lean` typechecks using **only Mathlib** (zero project/predecessor imports).
2. `Solution/Basic.lean` proves the exact kernel-definitionally identical theorem signatures
   of `Challenge/Basic.lean` with zero `sorry` and `-DwarningAsError=true`.
3. Every theorem below depends strictly on Lean's three standard foundational axioms
   `[propext, Classical.choice, Quot.sound]`.
-/

-- Mathlib-only comparator certificates (`Solution/Basic.lean`)
#print axioms CircleFiniteWidth.Challenge.smooth_and_frozen_inverse_width_law
#print axioms CircleFiniteWidth.Challenge.moving_relu_sqrt_width_separation
#print axioms CircleFiniteWidth.Challenge.large_grid_limits_and_pure_sliding

-- Theorem 1 (`formal/HeadlineSmooth.lean`, `formal/CounterexampleFlow.lean`)
#print axioms CircleFiniteWidth.HeadlineSmooth.smooth_law
#print axioms CircleFiniteWidth.HeadlineSmooth.frozen_law
#print axioms CircleFiniteWidth.HeadlineSmooth.frozen_every_seed
#print axioms CircleFiniteWidth.HeadlineSmooth.sharpness
#print axioms CircleFiniteWidth.HeadlineSmooth.physical
#print axioms CircleFiniteWidth.HeadlineSmooth.gap_of_positiveGram
#print axioms CircleFiniteWidth.Counterexample.actual_endpoint_infinite

-- Theorem 2 (`formal/HeadlineReLUComplete.lean`, `formal/HeadlineReLU.lean`, `formal/ReLUClarkeExperiment.lean`)
#print axioms CircleFiniteWidth.HeadlineReLU.coupled_law
#print axioms CircleFiniteWidth.HeadlineReLU.mixed_endpoint
#print axioms CircleFiniteWidth.HeadlineReLU.constant_endpoint
#print axioms CircleFiniteWidth.HeadlineReLU.separation
#print axioms CircleFiniteWidth.HeadlineReLU.common_split_event
#print axioms CircleFiniteWidth.HeadlineReLU.populationReference_eq
#print axioms CircleFiniteWidth.HeadlineReLU.shortfall_eq
#print axioms CircleFiniteWidth.ReLUClarkeExperiment.exists_selection
#print axioms CircleFiniteWidth.ReLUClarkeExperiment.every_seed_endpoint
#print axioms CircleFiniteWidth.ReLUClarkeExperiment.integrable_contrast

-- Theorem 3 (`formal/HeadlineReLU.lean`, `formal/KappaConstLimit.lean`, `formal/KappaPositive.lean`, `formal/MixedTransport.lean`)
#print axioms CircleFiniteWidth.HeadlineReLU.coefficient_limits
#print axioms CircleFiniteWidth.HeadlineReLU.pure_sliding
#print axioms CircleConstKappa.physical_paired
#print axioms CircleConstKappa.paired_pos
#print axioms CircleConstKappa.paired_limit
#print axioms CircleConstKappa.normalized_limit
#print axioms CircleConstKappa.enclosure
#print axioms CircleKappa.continuumPaired_enclosure
#print axioms CircleKappa.constant_target_paired_pos
#print axioms CircleFiniteMesh.all_odd_positive
#print axioms CircleFiniteMesh.physical_limit
#print axioms CircleFiniteMesh.physical_limit_interval

-- Supporting pillars (`formal/MirrorParity.lean`, `formal/ClarkeKink.lean`, `formal/StrataEndpoint*.lean`)
#print axioms MirrorParity.smooth_grid_parity
#print axioms MirrorParity.frozen_grid_parity
#print axioms MirrorParity.compact_flow_quadratic
#print axioms CircleKink.sliding_integral
#print axioms CircleKink.oriented_gaussian_weight
#print axioms CircleStrataEndpoint.live_clarke_endpoint
#print axioms CircleStrataEndpoint.frozen_clarke_endpoint
#print axioms CircleStrataEndpointAudit.live_radius_mean
#print axioms CircleStrataEndpointAudit.measurable_endpoints
#print axioms CircleStrataEndpointAudit.exists_borel_endpoint_map
#print axioms CircleStrataEndpointAudit.uniform_circle_readout
#print axioms CircleStrataEndpointAudit.frozen_clarke_singleton
#print axioms CircleStrataFlowExistence.exists_borel_global_clarke_flow
#print axioms CircleStrataFlowExistence.exists_borel_live
