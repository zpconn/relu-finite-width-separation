module
public import ReLUResonance
import all ReLUResonance
import all CircleKernelIdentification
import all SmoothCoercivity
import all SmoothStaticAtom
import all MirrorParity
import all CircleEscape
import Mathlib.Tactic

/-! A marked hidden cone of Gaussian mass exactly one sixth lies inside the
single-active sector of node 1. Its binomial count supplies the pairs used in
the conditional anti-concentration argument. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Real MirrorParity CircleKernelIdentification
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.SmoothStaticAtom
open CircleFiniteWidth.ReLUResonance
namespace CircleFiniteWidth.ReLUSectorCount

def cone : Set Plane := {w | 0 < projection π w ∧ 0 < projection (π/3) w}
theorem cone_measurable : MeasurableSet cone := by
  have h (u : ℝ) : Measurable (projection u) := by unfold projection;fun_prop
  exact (measurableSet_lt measurable_const (h π)).inter (measurableSet_lt measurable_const (h (π/3)))

def mark := cone.indicator (fun _ => (1:ℝ))

theorem mean_mark : ∫ w, mark w ∂standardPair = 1/6 := by
  have h := cartesian_kernel_isotropic 1 π (π/3)
  have j := cartesian_kernel_isotropic 0 π (π/3)
  have hpi : π/3-π=-(2*π/3) := by ring
  have ca : cos (2*π/3) = -(1:ℝ)/2 := by
    rw [show 2*π/3=π-π/3 by ring,cos_pi_sub,cos_pi_div_three];ring
  simp only [cartesianKernel,polarNTK,zero_mul,one_mul,add_zero,hpi,cos_neg,
    abs_neg,abs_of_nonneg (show 0≤2*π/3 by positivity),
    angular_hidden _ (by positivity : 0≤2*π/3) (by linarith [pi_pos]),ca] at h j
  have mix : cartesianProduct scalarGate π (π/3) = 1/6 := by
    rw [j] at h
    field_simp [pi_ne_zero] at h
    nlinarith [pi_pos]
  rw [←mix,cartesianProduct]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : 0<projection π w <;> by_cases hz : 0<projection (π/3) w <;>
    simp [mark,cone,scalarGate,hw,hz,Set.indicator]

theorem grid_coords :
    circleGrid 3 0=(1,0) ∧ circleGrid 3 1=(-1/2,sqrt 3/2) ∧ circleGrid 3 2=(-1/2,-sqrt 3/2) := by
  have c1 : (2*π/3) = π - π/3 := by ring
  have c2 : (2*π/3)*2 = π + π/3 := by ring
  constructor
  · norm_num [circleGrid,CircleEscape.gridPoint]
  constructor
  · norm_num [circleGrid,CircleEscape.gridPoint,c1,cos_sub,sin_sub,cos_pi_div_three,sin_pi_div_three]
  · apply Prod.ext
    · change cos ((2*π/3)*2) = -1/2
      rw [c2,cos_add];norm_num [cos_pi_div_three]
    · change sin ((2*π/3)*2) = -sqrt 3/2
      rw [c2,sin_add];norm_num [sin_pi_div_three];ring

theorem in_sector {w : Plane} (hw : w∈cone) : sector 1 w := by
  rcases hw with ⟨hx,hy⟩
  simp only [projection,cos_pi,sin_pi, mul_zero,add_zero,mul_neg_one,
    cos_pi_div_three,sin_pi_div_three] at hx hy
  intro i
  fin_cases i <;> simp [grid_coords.1,grid_coords.2.1,grid_coords.2.2,dot] <;> nlinarith

def marked {L : ℕ} (w : Fin L → Plane) : Finset (Fin L) :=
  by classical exact Finset.univ.filter (fun j => w j∈cone)

theorem average_mark {L : ℕ} (w : Fin L → Plane) :
    SmoothCoercivity.average mark w = ((marked w).card:ℝ)/L := by
  classical
  simp [SmoothCoercivity.average,mark,Set.indicator,marked,Finset.sum_boole]

theorem low_count {L : ℕ} (hL : 0<L) :
    (samples standardPair L).real {w | ((marked w).card:ℝ)<L/12} ≤ 2*exp (-(1/288)*(L:ℝ)) := by
  let : IsProbabilityMeasure standardPair := (inferInstance : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  have tail := abs_average_tail (μ:=standardPair) (f:=mark) (K:=1) (e:=1/12)
    (measurable_const.indicator cone_measurable) (by norm_num)
    (fun w => by by_cases h : w∈cone <;> simp [mark,h]) (by norm_num) hL
  apply (measureReal_mono (μ:=samples standardPair L) (s₂:={w : Fin L → Plane | 1/12≤|average mark w-∫ w, mark w ∂standardPair|}) ?_).trans
    (tail.trans_eq (by norm_num))
  intro w hw
  change ((marked w).card:ℝ)<L/12 at hw
  change 1/12≤|average mark w-∫ w, mark w ∂standardPair|
  rw [mean_mark,average_mark]
  have h : ((marked w).card:ℝ)/L < 1/12 := (div_lt_iff₀ (by exact_mod_cast hL : 0<(L:ℝ))).mpr (by linarith)
  exact le_abs.mpr (Or.inr (by linarith))

end CircleFiniteWidth.ReLUSectorCount
