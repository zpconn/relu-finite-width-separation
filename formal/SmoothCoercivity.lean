module
public import MirrorParity
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all MirrorParity
import Mathlib.Tactic

/-! Coercivity from the neurons inside a fixed bounded initialization set.
The event retains their original normalization by the full number of pairs. -/
public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators Topology
namespace CircleFiniteWidth.SmoothCoercivity

variable {Θ : Type*} [MeasurableSpace Θ]

def samples (μ : Measure Θ) (L : ℕ) : Measure (Fin L → Θ) :=
  Measure.pi (fun _ => μ)

instance {μ : Measure Θ} [IsProbabilityMeasure μ] (L : ℕ) :
    IsProbabilityMeasure (samples μ L) := by unfold samples;infer_instance

def average {L : ℕ} (f : Θ → ℝ) (w : Fin L → Θ) := (∑ k, f (w k))/(L:ℝ)

private theorem upper {μ : Measure Θ} [IsProbabilityMeasure μ] {f : Θ → ℝ}
    {K e : ℝ} (hm : Measurable f) (hK : 0<K) (hf : ∀ x, |f x|≤K) (he : 0<e)
    {L : ℕ} (hL : 0<L) :
    (samples μ L).real {w | e ≤ average f w - ∫ x, f x ∂μ} ≤
      exp (-(e^2/(2*K^2))*(L:ℝ)) := by
  let Y := fun x => f x - ∫ u, f u ∂μ
  have ym : Measurable Y := hm.sub_const _
  let v : ℝ≥0 := (‖K-(-K)‖₊/2)^2
  have sY : HasSubgaussianMGF Y v μ := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable
    (ae_of_all μ fun x => abs_le.mp (hf x))
  have hind : iIndepFun (fun (k : Fin L) w => Y (w k)) (samples μ L) :=
    iIndepFun_pi fun _ => ym.aemeasurable
  have sub (k : Fin L) : HasSubgaussianMGF (fun w => Y (w k)) v (samples μ L) := by
    have mp := measurePreserving_eval (fun _ : Fin L => μ) k
    change HasSubgaussianMGF (Y ∘ (Function.eval k)) v (Measure.pi (fun _ : Fin L => μ))
    apply HasSubgaussianMGF.of_map mp.measurable.aemeasurable
    rwa [mp.map_eq]
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
    (s:=Finset.univ) (fun i _ => sub i) (mul_nonneg he.le (Nat.cast_nonneg L))
  have nL : (0:ℝ)<L := by exact_mod_cast hL
  have incl : {w | e≤average f w - ∫ x, f x ∂μ} ⊆
      {w : Fin L → Θ | e*(L:ℝ)≤∑ i, Y (w i)} := by
    intro w hw
    change e≤(∑ i, f (w i))/(L:ℝ) - ∫ x, f x ∂μ at hw
    have w' := (le_div_iff₀ nL).mp (show e+(∫ x, f x ∂μ)≤(∑ i, f (w i))/(L:ℝ) by linarith)
    simp only [mem_ofPred_eq,Y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  apply (measureReal_mono incl).trans (h.trans_eq _)
  have vv : (v:ℝ)=K^2 := by simp [v,Real.norm_eq_abs,abs_of_pos hK,show K - -K=2*K by ring]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_mul,
    NNReal.coe_natCast,vv]
  congr 1
  field_simp

theorem abs_average_tail {μ : Measure Θ} [IsProbabilityMeasure μ] {f : Θ → ℝ}
    {K e : ℝ} (hm : Measurable f) (hK : 0<K) (hf : ∀ x, |f x|≤K) (he : 0<e)
    {L : ℕ} (hL : 0<L) :
    (samples μ L).real {w | e ≤ |average f w - ∫ x, f x ∂μ|} ≤
      2*exp (-(e^2/(2*K^2))*(L:ℝ)) := by
  let A := {w : Fin L → Θ | e≤average f w - ∫ x, f x ∂μ}
  let B := {w : Fin L → Θ | e≤average (fun x => -f x) w - ∫ x, -f x ∂μ}
  have p := upper (μ:=μ) hm hK hf he hL
  have n := upper (μ:=μ) hm.neg hK (fun x => (abs_neg (f x)).symm ▸ hf x) he hL
  have sub : {w | e ≤ |average f w - ∫ x, f x ∂μ|} ⊆ A∪B := by
    intro w hw
    change e ≤ |average f w - ∫ x, f x ∂μ| at hw
    rcases le_abs.mp hw with h|h
    · exact Or.inl h
    · right
      simp [B,average,integral_neg,neg_div] at h ⊢
      linarith
  apply (measureReal_mono sub).trans ((measureReal_union_le A B).trans _)
  rw [two_mul]
  exact add_le_add p n

/-- The retained neuron mask is fixed at initialization. -/
def retained (size : Θ → ℝ) (R : ℕ) (f : Θ → ℝ) :=
  {x | size x≤(R:ℝ)}.indicator f

theorem mean_retained_tendsto {μ : Measure Θ} {f size : Θ → ℝ} (mf : Measurable f)
    (mb : Measurable size) (hi : Integrable f μ) :
    Tendsto (fun R : ℕ => ∫ x, retained size R f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · exact fun R => (mf.indicator (measurableSet_le mb measurable_const)).aestronglyMeasurable
  · exact hi.norm
  · intro R
    exact ae_of_all μ fun x => by
      by_cases hx : size x ≤ R <;> simp [retained,hx]
  · apply ae_of_all;intro x
    obtain ⟨k,hk⟩ := exists_nat_ge (size x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [retained,hk.trans (Nat.cast_le.mpr hn)]

variable {ι : Type*} [Fintype ι]

def entryEvent {L : ℕ} (μ : Measure Θ) (size : Θ → ℝ) (R : ℕ) (A : ι → Θ → ℝ) (e : ℝ) :
    Set (Fin L → Θ) := {w | ∀ k, |average (retained size R (A k)) w -
      ∫ x, retained size R (A k) x ∂μ| < e}

/-- The two rates and both matrix indices can be included in the same finite
index type. Neither the truncation radius nor the rate in the exponent depends
on the number of independent mirrored pairs. -/
theorem simultaneous_entries {μ : Measure Θ} [IsProbabilityMeasure μ] (A : ι → Θ → ℝ)
    (size : Θ → ℝ) (mb : Measurable size) (mf : ∀ k, Measurable (A k))
    (hi : ∀ k, Integrable (A k) μ)
    (bound : ∀ R : ℕ, ∃ K : ℝ, ∀ k x, size x≤R → |A k x|≤K)
    {e : ℝ} (he : 0<e) :
    ∃ R : ℕ, (∀ k, |(∫ x, retained size R (A k) x ∂μ)-(∫ x, A k x ∂μ)| < e) ∧
      ∃ c : ℝ, 0<c ∧ ∀ L : ℕ, 0<L →
        MeasurableSet (entryEvent (L:=L) μ size R A e) ∧
        (samples μ L).real (entryEvent (L:=L) μ size R A e)ᶜ ≤
          2*(Fintype.card ι:ℝ)*exp (-c*(L:ℝ)) := by
  have close (k : ι) : ∀ᶠ R in atTop, |(∫ x, retained size R (A k) x ∂μ)-(∫ x, A k x ∂μ)|<e := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (mean_retained_tendsto (mf k) mb (hi k)) e he)
  obtain ⟨R,hR⟩ := (Filter.eventually_all.mpr close).exists
  obtain ⟨K,hK⟩ := bound R
  let B := |K|+1
  have pb : 0<B := by dsimp [B];positivity
  let F := fun k => retained size R (A k)
  have mF (k : ι) : Measurable (F k) := (mf k).indicator (measurableSet_le mb measurable_const)
  have bk (k : ι) (x : Θ) : |F k x|≤B := by
    by_cases hx : size x≤R
    · simpa [F,retained,hx] using (show |A k x|≤B by dsimp [B];linarith [hK k x hx,le_abs_self K])
    · simp [F,retained,hx,pb.le]
  refine ⟨R,hR,e^2/(2*B^2),by positivity,?_⟩
  intro L hL
  let bad := fun k => {w : Fin L → Θ | e ≤ |average (F k) w - ∫ x, F k x ∂μ|}
  have meas (k : ι) : Measurable (average (L:=L) (F k)) := by
    unfold average
    fun_prop (disch := exact mF k)
  constructor
  · change MeasurableSet {w : Fin L → Θ | ∀ k, |average (F k) w - ∫ x, F k x ∂μ|<e}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun k => measurableSet_lt
      (continuous_abs.measurable.comp ((meas k).sub_const (∫ x, F k x ∂μ))) measurable_const)
  · have sub : (entryEvent (L:=L) μ size R A e)ᶜ ⊆ ⋃ k, bad k := by
      intro w hw
      by_contra h
      apply hw;intro k
      exact lt_of_not_ge fun hk => h (mem_iUnion.mpr ⟨k,hk⟩)
    apply (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le bad).trans _)
    calc
      ∑ k, (samples μ L).real (bad k) ≤ ∑ _k : ι, 2*exp (-(e^2/(2*B^2))*(L:ℝ)) :=
        Finset.sum_le_sum (fun k _ => abs_average_tail (mF k) pb (bk k) he hL)
      _ = _ := by simp;ring

def quad {N : ℕ} (K : Fin N → Fin N → ℝ) (v : Fin N → ℝ) :=
  ∑ i, ∑ j, v i * K i j * v j

def Coercive {N : ℕ} (K : Fin N → Fin N → ℝ) (lam : ℝ) :=
  ∀ v, lam * (∑ i, v i ^ 2) ≤ quad K v

/-- A fixed finite matrix with uniformly perturbed entries loses at most
the dimension times the entrywise error in its Rayleigh bound. -/
theorem coercive_perturb {N : ℕ} {A B : Fin N → Fin N → ℝ} {lam e : ℝ}
    (h : Coercive A lam) (he : 0≤e) (err : ∀ i j, |B i j - A i j|≤e) :
    Coercive B (lam-(N:ℝ)*e) := by
  intro v
  have cell (i j : Fin N) : v i * A i j * v j - v i * B i j * v j ≤
      e * ((v i)^2+(v j)^2)/2 := by
    have q : |v i| * |v j| ≤ ((v i)^2+(v j)^2)/2 := by
      nlinarith only [sq_nonneg (|v i|-|v j|),sq_abs (v i),sq_abs (v j)]
    have t := mul_le_mul_of_nonneg_left (err i j) (mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j)))
    have w := le_abs_self (-(v i*(B i j-A i j)*v j))
    rw [abs_neg,abs_mul,abs_mul] at w
    linarith only [w,t,mul_le_mul_of_nonneg_left q he]
  have budget : (∑ i, ∑ j, e * ((v i)^2+(v j)^2)/2)=(N:ℝ)*e*(∑ i, v i^2) := by
    simp_rw [mul_add,add_div,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
    simp_rw [←Finset.sum_div,←Finset.mul_sum]
    ring
  have d : quad A v-quad B v ≤ (N:ℝ)*e*(∑ i, v i^2) := by
    rw [←budget];unfold quad
    simp only [←Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => cell i j
  linarith only [h v,d]

abbrev Entry (N : ℕ) := Bool × Fin N × Fin N

def population {N : ℕ} (μ : Measure Θ) (A : Entry N → Θ → ℝ) (r : Bool) (i j : Fin N) :=
  ∫ x, A (r,i,j) x ∂μ

def empirical {N L : ℕ} (size : Θ → ℝ) (R : ℕ) (A : Entry N → Θ → ℝ)
    (w : Fin L → Θ) (r : Bool) (i j : Fin N) := average (retained size R (A (r,i,j))) w

theorem bounded_neuron_event {μ : Measure Θ} [IsProbabilityMeasure μ] {N : ℕ}
    (hN : 0<N) (A : Entry N → Θ → ℝ) (size : Θ → ℝ) (mb : Measurable size)
    (mf : ∀ k, Measurable (A k)) (hi : ∀ k, Integrable (A k) μ)
    (bound : ∀ R : ℕ, ∃ K : ℝ, ∀ k x, size x≤R → |A k x|≤K)
    {lam : ℝ} (hl : 0<lam) (gap : ∀ r, Coercive (population μ A r) lam) :
    ∃ R : ℕ, (∀ r, Coercive (population μ (fun k => retained size R (A k)) r) (3*lam/4)) ∧
      ∃ c : ℝ, 0<c ∧ ∀ L : ℕ, 0<L → ∃ G : Set (Fin L → Θ), MeasurableSet G ∧
        (samples μ L).real Gᶜ ≤ 2*(Fintype.card (Entry N):ℝ)*exp (-c*(L:ℝ)) ∧
        ∀ w∈G, ∀ r, Coercive (empirical size R A w r) (lam/2) := by
  have pn : (0:ℝ)<N := by exact_mod_cast hN
  let e := lam/(4*(N:ℝ))
  have pe : 0<e := by dsimp [e];positivity
  have step : (N:ℝ)*e=lam/4 := by dsimp [e];field_simp
  obtain ⟨R,bias,c,pc,con⟩ := simultaneous_entries A size mb mf hi bound pe
  have trunc (r : Bool) : Coercive (population μ (fun k => retained size R (A k)) r) (3*lam/4) := by
    have t := coercive_perturb (gap r) pe.le (fun i j => (bias (r,i,j)).le)
    rw [step,show lam-lam/4=3*lam/4 by ring] at t
    exact t
  refine ⟨R,trunc,c,pc,?_⟩
  intro L pL
  obtain ⟨mg,bg⟩ := con L pL
  refine ⟨_,mg,bg,?_⟩
  intro w hw r
  have t := coercive_perturb (trunc r) pe.le (fun i j => (hw (r,i,j)).le)
  rw [step,show 3*lam/4-lam/4=lam/2 by ring] at t
  exact t

open MirrorParity

/-- Independent standard normal readout and both Cartesian hidden coordinates. -/
def gaussianParam : Measure Param :=
  (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

instance : IsProbabilityMeasure gaussianParam := by unfold gaussianParam;infer_instance

private theorem coordinates_L2 :
    MemLp (fun p : Param => p.1) 2 gaussianParam ∧
      MemLp (fun p : Param => p.2.1) 2 gaussianParam ∧
      MemLp (fun p : Param => p.2.2) 2 gaussianParam := by
  let g := gaussianReal 0 1
  have hi : MemLp id 2 g := memLp_id_gaussianReal' 2 (by norm_num)
  have fst : MeasurePreserving Prod.fst gaussianParam g := measurePreserving_fst
  have snd : MeasurePreserving Prod.snd gaussianParam (g.prod g) := measurePreserving_snd
  have w1 : MeasurePreserving Prod.fst (g.prod g) g := measurePreserving_fst
  have w2 : MeasurePreserving Prod.snd (g.prod g) g := measurePreserving_snd
  exact ⟨hi.comp_measurePreserving fst,hi.comp_measurePreserving (w1.comp snd),hi.comp_measurePreserving (w2.comp snd)⟩

/-- Normalization as in the residual evolution: the kernel atom already
includes division by the grid size, separately from averaging the neurons. -/
def gridAtom {N : ℕ} (rate : Bool → ℝ) (sites : Fin N → Site) (k : Entry N) (p : Param) :=
  kernel (rate k.1) (sites k.2.1) (sites k.2.2) p / (N:ℝ)

theorem gridAtom_integrable {N : ℕ} (rate : Bool → ℝ) (sites : Fin N → Site)
    (bound : ∀ i, ∃ B : ℝ≥0, ∀ z, ‖deriv (sites i).act z‖₊≤B) (k : Entry N) :
    Integrable (gridAtom rate sites k) gaussianParam := by
  obtain ⟨ha,hw1,hw2⟩ := coordinates_L2
  have v2 (i : Fin N) : MemLp (fun p : Param => val (sites i) p.2) 2 gaussianParam := by
    obtain ⟨B,hB⟩ := bound i
    let u := sites i
    have hlip : LipschitzWith B u.act := lipschitzWith_of_nnnorm_deriv_le
      (u.smooth.differentiable (by decide)) hB
    have dot2 : MemLp (fun p : Param => dot p.2 u.x) 2 gaussianParam :=
      (hw1.const_mul u.x.1).add (hw2.const_mul u.x.2)
    have major := (memLp_const (μ:=gaussianParam) (p:=2) |u.act 0|).add (dot2.norm.const_mul (B:ℝ))
    apply major.mono'
    · apply Continuous.aestronglyMeasurable
      exact u.smooth.continuous.comp (by unfold dot;fun_prop)
    · apply ae_of_all;intro p
      have hd := hlip.dist_le_mul (dot p.2 u.x) 0
      simp only [Real.dist_eq,sub_zero] at hd
      change |u.act (dot p.2 u.x)|≤|u.act 0|+(B:ℝ)*|dot p.2 u.x|
      linarith only [hd,abs_sub_abs_le_abs_sub (u.act (dot p.2 u.x)) (u.act 0)]
  have prod := (v2 k.2.1).integrable_mul (v2 k.2.2)
  have aa := ha.integrable_mul ha
  let u := sites k.2.1
  let v := sites k.2.2
  obtain ⟨Bu,bU⟩ := bound k.2.1
  obtain ⟨Bv,bV⟩ := bound k.2.2
  have sl (s : Site) : Continuous (fun p : Param => slope s p.2) :=
    (s.smooth.continuous_deriv (by decide)).comp (by unfold dot;fun_prop)
  have hidd := (aa.mul_bdd ((sl u).mul (sl v)).aestronglyMeasurable
    (c:=(Bu:ℝ)*(Bv:ℝ)) (ae_of_all gaussianParam (fun p => by
      change |slope u p.2*slope v p.2| ≤ (Bu:ℝ)*(Bv:ℝ)
      rw [abs_mul]
      apply mul_le_mul _ _ (abs_nonneg _) Bu.coe_nonneg
      · exact_mod_cast bU (dot p.2 u.x)
      · exact_mod_cast bV (dot p.2 v.x)))).const_mul ((rate k.1)*dot u.x v.x)
  apply (prod.add hidd).div_const (N:ℝ) |>.congr
  apply ae_of_all; intro p
  change (val u p.2 * val v p.2 + rate k.1*dot u.x v.x*((p.1*p.1)*(slope u p.2*slope v p.2)))/(N:ℝ) =
    (val u p.2 * val v p.2 + rate k.1*p.1^2*slope u p.2*slope v p.2*dot u.x v.x)/(N:ℝ)
  ring

/-- The true normalized physical smooth kernel on a finite grid, with a
fixed positive population Rayleigh gap at both rates and no truncation or
concentration hypothesis. An iid sample of L atoms represents 2L neurons. -/
theorem smooth_gaussian_event {N : ℕ} (hN : 0<N) (rate : Bool → ℝ) (sites : Fin N → Site)
    (bound : ∀ i, ∃ B : ℝ≥0, ∀ z, ‖deriv (sites i).act z‖₊≤B)
    {lam : ℝ} (hl : 0<lam)
    (gap : ∀ r, Coercive (population gaussianParam (gridAtom rate sites) r) lam) :
    ∃ R : ℕ, (∀ r, Coercive (population gaussianParam
      (fun k => retained (fun p : Param => ‖p‖) R (gridAtom rate sites k)) r) (3*lam/4)) ∧
      ∃ c : ℝ, 0<c ∧ ∀ L : ℕ, 0<L → ∃ G : Set (Fin L → Param), MeasurableSet G ∧
        (samples gaussianParam L).real Gᶜ ≤ 2*(Fintype.card (Entry N):ℝ)*exp (-c*(L:ℝ)) ∧
        ∀ w∈G, ∀ r, Coercive (empirical (fun p : Param => ‖p‖) R (gridAtom rate sites) w r) (lam/2) := by
  have cont (k : Entry N) : Continuous (gridAtom rate sites k) :=
    (kernel_differentiable _ _ _).continuous.div_const _
  apply bounded_neuron_event hN _ _ continuous_norm.measurable (fun k => (cont k).measurable)
    (gridAtom_integrable rate sites bound) _ hl gap
  intro R
  choose M upper using fun k => (isCompact_closedBall (0:Param) (R:ℝ)).exists_bound_of_continuousOn
    ((cont k).continuousOn)
  refine ⟨∑ k, |M k|,?_⟩
  intro k x hx
  have b := upper k x (by simpa [Metric.mem_closedBall] using hx)
  exact b.trans ((le_abs_self _).trans (Finset.single_le_sum (f:=fun i => |M i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ k)))

/-- A globally frozen neuron trains with the binary activation selected by
its initial hidden direction. Both members of a mirrored pair use that mask. -/
def gate (x : Plane) (p : Param) : ℝ := if 0<dot p.2 x then 1 else 0

def frozenAtom {N : ℕ} (rate : Bool → ℝ) (x : Fin N → Plane) (k : Entry N) (p : Param) :=
  kernel (rate k.1) (frozenSite (gate (x k.2.1) p) (x k.2.1))
    (frozenSite (gate (x k.2.2) p) (x k.2.2)) p / (N:ℝ)

private def active {N : ℕ} (x : Fin N → Plane) (k : Entry N) :=
  {p : Param | 0 < dot p.2 (x k.2.1) ∧ 0 < dot p.2 (x k.2.2)}

private theorem measurable_active {N : ℕ} (x : Fin N → Plane) (k : Entry N) :
    MeasurableSet (active x k) := by
  unfold active
  have m (i : Fin N) : Measurable (fun p : Param => dot p.2 (x i)) := by unfold dot;fun_prop
  exact (measurableSet_lt measurable_const (m k.2.1)).inter (measurableSet_lt measurable_const (m k.2.2))

private theorem frozenAtom_eq {N : ℕ} (rate : Bool → ℝ) (x : Fin N → Plane) (k : Entry N) :
    frozenAtom rate x k = (active x k).indicator (gridAtom rate (fun i => frozenSite 1 (x i)) k) := by
  have V (g : ℝ) (u w : Plane) : val (frozenSite g u) w=g*dot w u := rfl
  funext p
  by_cases hi : 0 < dot p.2 (x k.2.1) <;> by_cases hj : 0 < dot p.2 (x k.2.2) <;>
    simp [active,frozenAtom,gridAtom,kernel,V,gate,hi,hj]

theorem frozen_gaussian_event {N : ℕ} (hN : 0<N) (rate : Bool → ℝ) (x : Fin N → Plane)
    {lam : ℝ} (hl : 0<lam)
    (gap : ∀ r, Coercive (population gaussianParam (frozenAtom rate x) r) lam) :
    ∃ R : ℕ, (∀ r, Coercive (population gaussianParam
      (fun k => retained (fun p : Param => ‖p‖) R (frozenAtom rate x k)) r) (3*lam/4)) ∧
      ∃ c : ℝ, 0<c ∧ ∀ L : ℕ, 0<L → ∃ G : Set (Fin L → Param), MeasurableSet G ∧
        (samples gaussianParam L).real Gᶜ ≤ 2*(Fintype.card (Entry N):ℝ)*exp (-c*(L:ℝ)) ∧
        ∀ w∈G, ∀ r, Coercive (empirical (fun p : Param => ‖p‖) R (frozenAtom rate x) w r) (lam/2) := by
  let sites := fun i => frozenSite 1 (x i)
  have lin (i : Fin N) : ∃ B : ℝ≥0, ∀ z, ‖deriv (sites i).act z‖₊≤B := by
    refine ⟨1,fun z => ?_⟩
    simp [sites,frozenSite]
  have cont (k : Entry N) : Continuous (gridAtom rate sites k) :=
    (kernel_differentiable _ _ _).continuous.div_const _
  apply bounded_neuron_event hN _ _ continuous_norm.measurable _ _ _ hl gap
  · intro k;rw [frozenAtom_eq];exact (cont k).measurable.indicator (measurable_active _ _)
  · intro k;rw [frozenAtom_eq];exact (gridAtom_integrable rate sites lin k).indicator (measurable_active _ _)
  · intro R
    choose M upper using fun k => (isCompact_closedBall (0:Param) (R:ℝ)).exists_bound_of_continuousOn
      ((cont k).continuousOn)
    refine ⟨∑ k, |M k|,?_⟩
    intro k p hp
    rw [frozenAtom_eq]
    by_cases h : p∈active x k
    · rw [indicator_of_mem h]
      exact (upper k p (by simpa [Metric.mem_closedBall] using hp)).trans
        ((le_abs_self _).trans (Finset.single_le_sum (f:=fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)))
    · rw [indicator_of_notMem h,abs_zero];positivity

/-- Continuous operator acting on Euclidean grid residuals in the usual
(unaveraged) Euclidean norm. The matrix itself includes the grid divisor. -/
def gridOp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  A.toEuclideanLin.toContinuousLinearMap

theorem gridOp_inner {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ v (gridOp A v) = quad A (fun i => v i) := by
  rw [PiLp.inner_apply]
  change (∑ i, inner ℝ (v i) ((A.mulVec (fun j => v j)) i)) = _
  simp only [Real.inner_apply,Matrix.mulVec,dotProduct,quad,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring

theorem coercive_gridOp_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) :
    Coercive A lam ↔ ∀ v, lam * ‖v‖^2 ≤ inner ℝ v (gridOp A v) := by
  constructor
  · intro h v;rw [gridOp_inner,EuclideanSpace.real_norm_sq_eq];exact h _
  · intro h v
    have t := h (WithLp.toLp 2 v)
    rw [gridOp_inner,EuclideanSpace.real_norm_sq_eq] at t
    exact t

theorem mirror_pair_mean {N L : ℕ} (rate : Bool → ℝ) (sites : Fin N → Site)
    (R : ℕ) (w : Fin L → Param) (k : Entry N) :
    (∑ j, (retained (fun p : Param => ‖p‖) R (gridAtom rate sites k) (w j)
      + retained (fun p : Param => ‖p‖) R (gridAtom rate sites k) (reflect (w j))))/(2*(L:ℝ)) =
    empirical (fun p : Param => ‖p‖) R (gridAtom rate sites) w k.1 k.2.1 k.2.2 := by
  have nr (p : Param) : ‖reflect p‖=‖p‖ := by simp [reflect_apply,Prod.norm_def]
  have m (p : Param) : retained (fun q : Param => ‖q‖) R (gridAtom rate sites k) (reflect p)
      = retained (fun q : Param => ‖q‖) R (gridAtom rate sites k) p := by
    simp only [retained,indicator,mem_ofPred_eq,nr,gridAtom,kernel_reflect]
  simp_rw [m,←two_mul]
  rw [← Finset.mul_sum]
  unfold empirical average
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]

end CircleFiniteWidth.SmoothCoercivity
