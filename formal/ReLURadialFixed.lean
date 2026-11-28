module
public import ReLUFaceSamples
public import ReLURadialBulk
public import ReLUTypicalResidual
public import ReLURowTail
import all ReLURadialBulk
import all ReLURadialAtom
import all ReLUTubeMeasure
import all ReLUCutoff
import all ReLURowTail
import all ReLURadialMajorant
import all FiniteKappaMesh
import all CircleFlowPath
import all MirrorParity
import all MirrorDrift
import all CircleTangentDrift
import Mathlib.Tactic

/-! For a fixed Cartesian draw away from the finitely many training planes,
the two radial query atoms change by o(1/√m) uniformly across other draws. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real MirrorParity CircleFlowPath CircleTangentDrift
open CircleStrataDynamics (widthScale)
open scoped Topology
namespace CircleFiniteWidth.ReLURadialFixed
open ReLURadialAtom ReLURadialBulk ReLUTubeProbability ReLUExperiment ReLUFaceSamples
open ReLUUniformTracking ReLUMirroredLocalization ReLUTargetModes ReLUTypicalResidual

def value (τ : ℝ) (x : Plane) (p : Param) :=
  (hiddenRadius p.2*max (MirrorParity.dot p.2 x) 0+τ*p.1^2*(max (MirrorParity.dot p.2 x) 0/hiddenRadius p.2))/π

theorem measurable_value (τ : ℝ) (x : Plane) : Measurable (value τ x) := by
  unfold value hiddenRadius MirrorParity.dot; fun_prop

theorem value_eq {m : ℕ} (τ : ℝ) (x : Plane) (s : State m) (j : Fin m) (g : ℝ)
    (ag : Admissible (pre s j x) g) :
    radialAtom τ x g (ReLUBulk.neuron s j)=value τ x (ReLUBulk.neuron s j) :=
  gate_free τ x g _ ag

def change {m : ℕ} (τ : ℝ) (x : Plane) (s v : State m) (j : Fin m) :=
  value τ x (ReLUBulk.neuron v j)-value τ x (ReLUBulk.neuron s j)

theorem first_order {m : ℕ} {τ ρ : ℝ} {x : Plane} {s v : State m} (j : Fin m)
    (hρ : 0≤ρ) (hu : ρ≤1) (hx : UnitInput x) (tube : Tube ρ s v)
    (rad : 0<hiddenRadius (ReLUBulk.neuron s j).2) :
    |change τ x s v j|≤ ReLURowTail.rowFactor τ*ρ*radialMajorant (ReLUBulk.neuron s j) := by
  have a := tube_bound hρ hu τ x hx j tube _ _ (actualGate_admissible (pre s j x))
    (actualGate_admissible (pre v j x)) rad
  simpa only [value_eq _ _ _ _ _ (actualGate_admissible _),change,ReLURowTail.rowFactor] using a

theorem raw_length {m : ℕ} (s : State m) (j : Fin m) :
    length s j=√(energy (ReLUBulk.neuron s j)) := by
  rw [←sqrt_sq (show 0≤length s j from sqrt_nonneg _),length_sq]
  congr 1
  unfold energy ReLUBulk.neuron
  ring

theorem radius_le_length {m : ℕ} (s : State m) (j : Fin m) : hiddenRadius (ReLUBulk.neuron s j).2 ≤ length s j := by
  apply (sq_le_sq₀ (sqrt_nonneg _) (sqrt_nonneg _)).mp
  change (hiddenRadius (ReLUBulk.neuron s j).2)^2 ≤ (length s j)^2
  rw [hiddenRadius,sq_sqrt (by positivity),length_sq]
  dsimp [ReLUBulk.neuron]
  linarith only [sq_nonneg (s (j,0))]

theorem mirror_sample {L : ℕ} (z : Sample L) (j : Fin L) :
    ReLUBulk.neuron (initial z) (particle j false)=z j ∧
    ReLUBulk.neuron (initial z) (particle j true)=reflect (z j) := by
  constructor <;> apply particle_initial

theorem compact_path {m : ℕ} {s v : State m} (j : Fin m) {ρ : ℝ} (tube : Tube ρ s v)
    {D R : ℝ} (len : length s j=D) (rad : hiddenRadius (ReLUBulk.neuron s j).2=R)
    (one : ρ*D≤1) (small : ρ*D≤R/2) :
    ReLUBulk.neuron v j∈annulus (D+1) (R/2) := by
  have mv : length (v-s) j ≤ ρ*D := len ▸ tube j
  have dist' : ‖ReLUBulk.neuron v j-ReLUBulk.neuron s j‖ ≤ ρ*D := (norm_le_length (v-s) j).trans mv
  have dr := (radius_motion (ReLUBulk.neuron v j).2 (ReLUBulk.neuron s j).2).trans
    ((radius_le_length (v-s) j).trans mv)
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    have a := norm_add_le (ReLUBulk.neuron v j-ReLUBulk.neuron s j) (ReLUBulk.neuron s j)
    rw [sub_add_cancel] at a
    linarith only [a,dist',one,norm_le_length s j,len]
  · change R/2 ≤ hiddenRadius (ReLUBulk.neuron v j).2
    linarith only [rad,small,(abs_le.mp dr).1]

theorem sample_regular {N : ℕ} (u : Fin N) :
    ∀ᵐ p ∂SmoothCoercivity.gaussianParam, 0<hiddenRadius p.2 ∧
      ∀ i : Fin N, MirrorParity.dot p.2 (circleInput N i)≠0 := by
  have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ:=0) (by norm_num : (1:NNReal) ≠ 0)
  have hz : ∀ᵐ x ∂ReLUTubeMeasure.normal, x ≠ 0 := by rw [ae_iff];simp
  have faces (i : Fin N) : ∀ᵐ p ∂SmoothCoercivity.gaussianParam, MirrorParity.dot p.2 (circleInput N i)≠0 := by
    have h := (ReLUTubeMeasure.faceChart_law (CircleFiniteMesh.angle N i)).quasiMeasurePreserving.tendsto_ae.eventually
      ((measurePreserving_snd (μ:=ReLUTubeMeasure.markLaw)).quasiMeasurePreserving.tendsto_ae.eventually hz)
    filter_upwards [h] with p hp
    change cos (CircleFiniteMesh.angle N i)*p.2.1+sin (CircleFiniteMesh.angle N i)*p.2.2 ≠ 0
    simpa only [ReLUTubeMeasure.faceChart_coords] using hp
  filter_upwards [ae_all_iff.mpr faces] with p h
  refine ⟨?_,h⟩
  have nz := h u
  rw [hiddenRadius,sqrt_pos]
  by_contra! he
  have x : p.2.1=0 := by nlinarith [sq_nonneg p.2.2,sq_nonneg p.2.1]
  have y : p.2.2=0 := by nlinarith [sq_nonneg p.2.2,sq_nonneg p.2.1]
  simp [MirrorParity.dot,x,y] at nz

theorem area_le {N m : ℕ} {x : Fin N→Plane} {y : Fin N→ℝ} {s : ℝ→State m} {ε τ t T R : ℝ}
    (F : IsFlow x y ε τ t s) (ht : t∈Icc 0 T) (hR : 0≤R)
    (bd : ∀ s'∈Icc 0 t, ‖residual x y ε (s s')‖≤R) :
    residualArea (fun u => residual x y ε (s u)) t≤T*R := by
  unfold residualArea
  have r : ContinuousOn (fun u => residual x y ε (s u)) (uIcc 0 t) :=
    continuousOn_pi.mpr fun i => (residual_ac F i).continuousOn
  have h := intervalIntegral.integral_mono_on (μ:=volume) ht.1 r.norm.intervalIntegrable intervalIntegrable_const bd
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right ht.2 hR)

/-- The constants can depend on the marked draw. They are independent of all
other Gaussian coordinates, the selected solution and the observation time. -/
theorem fixed_pair {N : ℕ} [NeZero N] (hn : 3≤N) (odd : Odd N) (u : Fin N) (β : ℝ) (q : Bool)
    (T : ℝ) (hT : 0≤T) (p : Param) (rad : 0<hiddenRadius p.2)
    (away : ∀ i : Fin N,MirrorParity.dot p.2 (circleInput N i)≠0) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ L : ℕ in atTop, ∀ (Z : Trajectories L), Physical (target N β) Z →
      ∀ z∈typicalSet (target N β) L, ∀ j : Fin L,z j=p → ∀ t∈Icc 0 T,
      let Δ := change (SmoothBias.rate q) (circleInput N u) (initial z) (Z q z t)
      |Δ (particle j false)+Δ (particle j true)| ≤ K*widthScale (L+L)*radius (target N β) L := by
  let D := √(energy p)
  let R := hiddenRadius p.2
  let τ := SmoothBias.rate q
  let y := target N β
  let U := √N*initialSize y
  have hD : 0≤D := sqrt_nonneg _
  have hU : 0≤U := mul_nonneg (sqrt_nonneg _) (norm_nonneg _)
  obtain ⟨C,hC,est⟩ := off_face_radial (circleInput N) u τ (D+1) (R/2) (half_pos rad)
  have rho : Tendsto (radius y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
  have h := rho.mul_const D
  rw [zero_mul] at h
  have all : ∀ᶠ L : ℕ in atTop, ∀ i : Fin N,radius y L*D < |MirrorParity.dot p.2 (circleInput N i)| :=
    eventually_all.mpr fun i => h.eventually_lt_const (abs_pos.mpr (away i))
  refine ⟨C*D*(T*U),by positivity,?_⟩
  filter_upwards [typical_localization hn odd y,raw_bounds hn odd β,all,
    h.eventually_le_const (by norm_num : (0:ℝ)<1),h.eventually_le_const (half_pos rad)] with L loc rawbd off one small
  intro Z P z good j drawn t ht Δ
  let s := Z q z
  let J := particle j false
  let M := particle j true
  have init : s 0=initial z := P.initial q z
  have jp : ReLUBulk.neuron (s 0) J=p := init ▸ (mirror_sample z j).1.trans drawn
  have mp : ReLUBulk.neuron (s 0) M=reflect p := init ▸ (mirror_sample z j).2.trans (congrArg _ drawn)
  have jl : length (s 0) J=D := by rw [raw_length,jp]
  have ml : length (s 0) M=D := by rw [raw_length,mp];simp [D,energy]
  have htube := (loc Z P z good q t ht.1).tube
  have out (i : Fin N) : radius y L*length (s 0) J < |pre (s 0) J (circleInput N i)| := by
    change _ < |MirrorParity.dot (ReLUBulk.neuron (s 0) J).2 (circleInput N i)|
    rw [jp,jl];exact off i
  have F := P.flow q z t ht.1
  have v := est F ht.1 J M grid_unit htube out (mp.trans (congrArg _ jp.symm)) (fun t' ht' =>
    ⟨compact_path J (htube t' ht') jl (congrArg (fun p : Param => hiddenRadius p.2) jp) one small,
     compact_path M (htube t' ht') ml (show hiddenRadius (ReLUBulk.neuron (s 0) M).2=R by rw [mp];rfl) one small⟩)
    (startGates (s t) u) (startGates_admissible (s t) u)
  have ar := area_le F ht hU (fun v hv => (rawbd Z P z good q v hv.1).1)
  have we : 0≤widthScale (L+L) := by unfold widthScale;positivity
  have rr : 0≤radius y L := by have hc := contraction_pos (NeZero.pos N); have hi : 0 ≤ initialSize y := norm_nonneg _; unfold radius radiusFactor;positivity
  have bound := mul_le_mul_of_nonneg_left ar (mul_nonneg (mul_nonneg (mul_nonneg hC we) rr) hD)
  dsimp only at v
  simp only [show Z q z=s from rfl] at v
  simp only [value_eq _ _ _ _ _ (startGates_admissible _ _ _),value_eq _ _ _ _ _ (actualGate_admissible _),abs_of_nonneg we,jl] at v
  change |change τ _ (initial z) (s t) J+change τ _ (initial z) (s t) M|≤_
  rw [←init]
  unfold change
  rw [show ∀ a b c d : ℝ, a-b+(c-d)=(a+c)-(b+d) by intros;ring]
  apply v.trans
  exact bound.trans_eq (by ring)

end CircleFiniteWidth.ReLURadialFixed
