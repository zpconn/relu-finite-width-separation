module
public import StrataDynamics
public import ClarkeKink
public import CircleTangentDrift
import all CircleFlowPath
import all CircleTangentDrift
import all StrataDynamics
import all ClarkeKink
import Mathlib.Tactic

/-! Normal-coordinate equation of a physical moving ReLU neuron and endpoint
primitives on a one-face tube. Both the hidden rate and the original absolute
readout occur in the coordinate scale. -/
@[expose] public section
noncomputable section
open CircleFlowPath Real MeasureTheory Set Filter
namespace CircleFiniteWidth.ReLUFacePrimitive

abbrev Plane := ℝ × ℝ
/-- Normal component of the hidden force with the readout and layer rate factored out. -/
def drive {N : ℕ} (x : Fin N → Plane) (i : Fin N) (g r : Fin N → ℝ) :=
  -((1/(N:ℝ))*∑ l, r l*(g l*CircleStrataDynamics.dot (x l) (x i)))

def ambient {N : ℕ} (x : Fin N → Plane) (i : Fin N) (g r : Fin N → ℝ) :=
  -((1/(N:ℝ))*∑ l ∈ Finset.univ.erase i, r l*(g l*CircleStrataDynamics.dot (x l) (x i)))

theorem split_drive {N : ℕ} (x : Fin N → Plane) (i : Fin N) (g g₀ r : Fin N → ℝ)
    (hi : CircleStrataDynamics.dot (x i) (x i)=1) (stable : ∀ l, l≠i → g l=g₀ l) :
    drive x i g r = ambient x i g₀ r + (-r i/N)*g i := by
  have eq : (∑ l ∈ Finset.univ.erase i, r l*(g l*CircleStrataDynamics.dot (x l) (x i))) =
    ∑ l ∈ Finset.univ.erase i, r l*(g₀ l*CircleStrataDynamics.dot (x l) (x i)) :=
    Finset.sum_congr rfl fun l hl => by rw [stable l (Finset.ne_of_mem_erase hl)]
  unfold drive ambient
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),eq,hi]
  ring

theorem drive_bound {N : ℕ} (x : Fin N → Plane) (i : Fin N) (g r : Fin N → ℝ)
    (hd : ∀ l, |CircleStrataDynamics.dot (x l) (x i)|≤1) (hg : ∀ l, |g l|≤1) :
    |drive x i g r| ≤ ‖r‖ := by
  have hn : (0:ℝ)<N := by exact_mod_cast (Fin.pos i)
  have each (l : Fin N) : |r l*(g l*CircleStrataDynamics.dot (x l) (x i))|≤‖r‖ := by
    have hr : |r l|≤‖r‖ := norm_le_pi_norm r l
    simpa only [abs_mul,mul_one] using mul_le_mul hr
      ((mul_le_mul (hg l) (hd l) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
  simp only [drive,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0≤1/(N:ℝ))]
  have b := Finset.abs_sum_le_sum_abs (fun l => r l*(g l*CircleStrataDynamics.dot (x l) (x i))) Finset.univ
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => each l)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  apply (mul_le_mul_of_nonneg_left (b.trans s) (by positivity : 0≤1/(N:ℝ))).trans_eq
  field_simp

theorem drive_sub {N : ℕ} (x : Fin N → Plane) (i : Fin N) (g r v : Fin N → ℝ) :
    drive x i g r-drive x i g v=drive x i g (r-v) := by
  simp [drive,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

/-- Pointwise reduction directly from the full-network Cartesian velocity at
any admissible time. Current gates are retained at the marked face. -/
theorem scaled_normal_derivative {m N : ℕ} (x : Fin N → Plane) (i : Fin N) (j : Fin m)
    {ε τ a₀ t : ℝ} (he : 0<ε) (hτ : 0<τ) (ha : a₀≠0)
    (p : ℝ → State m) (r : Fin N → ℝ) (g : Fin N → Fin m → ℝ)
    (hv : ∀ k, HasDerivAt (fun s => p s k)
      (velocity τ (fun l => row ε (p t) (x l) (g l)) r k) t) :
    HasDerivAt (fun s => pre (p s) j (x i)/(ε*τ*|a₀|))
      ((p t (j,0)/|a₀|)*drive x i (fun l => g l j) r) t := by
  let V := velocity τ (fun l => row ε (p t) (x l) (g l)) r
  have hp : HasDerivAt (fun s => pre (p s) j (x i)) (pre V j (x i)) t :=
    ((hv (j,1)).const_mul (x i).1).add ((hv (j,2)).const_mul (x i).2)
  apply (hp.div_const _).congr_deriv
  have h := CircleStrataDynamics.velocity_hidden τ ε x (p t) g r j (x i)
  rw [show pre V j (x i)=CircleStrataDynamics.dot (CircleStrataDynamics.hidden V j) (x i) by
    simp [pre,CircleStrataDynamics.dot,CircleStrataDynamics.hidden];ring,h]
  unfold drive
  field_simp [he.ne',hτ.ne',abs_ne_zero.mpr ha]

/-- Uniform error of the two scalar velocities, expressed in the actual
readout displacement and actual-versus-prescribed residual discrepancy. -/
theorem scalar_error {N : ℕ} (x : Fin N → Plane) (i : Fin N) (g g₀ r r₀ : Fin N → ℝ)
    (a a₀ : ℝ) (ha : a₀≠0) (hi : CircleStrataDynamics.dot (x i) (x i)=1)
    (hd : ∀ l, |CircleStrataDynamics.dot (x l) (x i)|≤1) (hg : ∀ l, |g l|≤1)
    (stable : ∀ l, l≠i → g l=g₀ l) :
    |(a/|a₀|)*drive x i g r-(a₀/|a₀|)*(ambient x i g₀ r₀+(-r₀ i/N)*g i)| ≤
      (|a-a₀|/|a₀|)*‖r‖ + ‖r-r₀‖ := by
  rw [←split_drive _ _ _ _ _ hi stable]
  rw [show (a/|a₀|)*drive x i g r-(a₀/|a₀|)*drive x i g r₀=
    ((a-a₀)/|a₀|)*drive x i g r + (a₀/|a₀|)*(drive x i g r-drive x i g r₀) by ring,drive_sub]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_div,abs_div,abs_abs,div_self (abs_ne_zero.mpr ha),one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (drive_bound _ _ _ _ hd hg) (by positivity))
    (drive_bound _ _ _ _ hd hg)


/-- A positive normal rescaling leaves the whole Clarke graph unchanged. -/
theorem rescaled_gate {w g d : ℝ} (hd : 0<d) (h : Admissible w g) :
    CircleKink.GateAt (w/d) g :=
  ⟨h.1,h.2.1,fun n => h.2.2.2 (by simpa using (div_lt_iff₀ hd).mp n),
    fun n => h.2.2.1 ((div_pos_iff_of_pos_right hd).mp n)⟩

/-- The exclusion of all unmarked tubes pins their actual gates even for a
Clarke selector taking a fractional value at the marked gate. -/
theorem off_gate {m : ℕ} {z v : State m} {x : Plane} {j : Fin m} {g ρ : ℝ}
    (hx : CircleTangentDrift.UnitInput x) (h : CircleTangentDrift.Tube ρ z v)
    (outside : ρ*CircleTangentDrift.length z j < |pre z j x|)
    (hg : Admissible (pre v j x) g) :
    g=CircleTangentDrift.actualGate (pre z j x) := by
  have q := CircleTangentDrift.gate_motion hx h (CircleTangentDrift.actualGate_admissible _) hg
  simpa [CircleTangentDrift.marginFlag,not_le.mpr outside,sub_eq_zero] using q

/-- Pointwise form preserving the specified compatible Cartesian gate selector. -/
theorem selected_face_step {m N : ℕ} {x : Fin N → Plane} {y : Fin N → ℝ}
    {ε τ t ρ : ℝ} (he : 0<ε) (hτ : 0<τ) {z : ℝ → State m} (i : Fin N) (j : Fin m)
    (ha : z 0 (j,0)≠0) (hi : CircleStrataDynamics.dot (x i) (x i)=1)
    (hx : ∀ l, CircleTangentDrift.UnitInput (x l))
    (hd : ∀ l, |CircleStrataDynamics.dot (x l) (x i)|≤1)
    (tube : CircleTangentDrift.Tube ρ (z 0) (z t))
    (outside : ∀ l, l≠i → ρ*CircleTangentDrift.length (z 0) j < |pre (z 0) j (x l)|)
    (r₀ : ℝ → Fin N → ℝ) (g : Fin N → Fin m → ℝ)
    (ag : ∀ l k, Admissible (pre (z t) k (x l)) (g l k))
    (v : ∀ p, HasDerivAt (fun s => z s p)
      (velocity τ (fun l => row ε (z t) (x l) (g l)) (residual x y ε (z t)) p) t) :
    let a₀ := z 0 (j,0)
    let Z := fun s => pre (z s) j (x i)/(ε*τ*|a₀|)
    let g₀ := fun l => CircleTangentDrift.actualGate (pre (z 0) j (x l))
    let r := fun s => residual x y ε (z s)
    ∃ e : ℝ, CircleKink.GateAt (Z t) (g i j) ∧
      HasDerivAt Z ((a₀/|a₀|)*(ambient x i g₀ (r₀ t)+(-r₀ t i/N)*(g i j))+e) t ∧
      |e| ≤ ((ρ*CircleTangentDrift.length (z 0) j)/|a₀|)*‖r t‖+‖r t-r₀ t‖ := by
  intro a₀ Z g₀ r
  let d := (z t (j,0)/|a₀|)*drive x i (fun k => g k j) (r t)
  let d₀ := (a₀/|a₀|)*(ambient x i g₀ (r₀ t)+(-r₀ t i/N)*(g i j))
  refine ⟨d-d₀,rescaled_gate (by dsimp [a₀];positivity) (ag i j),?_,?_⟩
  · change HasDerivAt Z (d₀+(d-d₀)) t
    rw [add_sub_cancel]
    exact scaled_normal_derivative x i j he hτ ha z (r t) g v
  · have err := scalar_error x i (fun k => g k j) g₀ (r t) (r₀ t) (z t (j,0)) a₀ ha hi hd
        (fun k => (abs_of_nonneg (ag k j).1).trans_le (ag k j).2.1)
        (fun k hk => off_gate (hx k) tube (outside k hk) (ag k j))
    have move := (CircleTangentDrift.readout_bound (z t-z 0) j).trans (tube j)
    exact err.trans (add_le_add
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right move (abs_nonneg _)) (norm_nonneg _)) le_rfl)

/-- Uniformly bounded additive perturbation of the limiting one-face velocity,
derived for every Cartesian gradient-flow realization on the physical tube,
for the reference residual indexed by physical time. -/
theorem physical_face_ode {m N : ℕ} {x : Fin N → Plane} {y : Fin N → ℝ}
    {ε τ T ρ : ℝ} (he : 0<ε) (hτ : 0<τ) {z : ℝ → State m} (i : Fin N) (j : Fin m)
    (F : IsFlow x y ε τ T z) (ha : z 0 (j,0)≠0)
    (hi : CircleStrataDynamics.dot (x i) (x i)=1)
    (hx : ∀ l, CircleTangentDrift.UnitInput (x l))
    (hd : ∀ l, |CircleStrataDynamics.dot (x l) (x i)|≤1)
    (tube : ∀ t∈uIcc 0 T, CircleTangentDrift.Tube ρ (z 0) (z t))
    (outside : ∀ l, l≠i → ρ*CircleTangentDrift.length (z 0) j < |pre (z 0) j (x l)|)
    (r₀ : ℝ → Fin N → ℝ) :
    let a₀ := z 0 (j,0)
    let Z := fun t => pre (z t) j (x i)/(ε*τ*|a₀|)
    let g₀ := fun l => CircleTangentDrift.actualGate (pre (z 0) j (x l))
    let r := fun t => residual x y ε (z t)
    ∀ᵐ t, t∈uIcc 0 T → ∃ g e : ℝ,
      CircleKink.GateAt (Z t) g ∧
      HasDerivAt Z ((a₀/|a₀|)*(ambient x i g₀ (r₀ t)+(-r₀ t i/N)*g)+e) t ∧
      |e| ≤ ((ρ*CircleTangentDrift.length (z 0) j)/|a₀|)*‖r t‖+‖r t-r₀ t‖ := by
  intro a₀ Z g₀ r
  filter_upwards [F.compatible] with t hc ht
  obtain ⟨g,ag,v⟩ := hc ht
  exact ⟨g i j,selected_face_step he hτ i j ha hi hx hd (tube t ht) outside r₀ g ag v⟩

private lemma ac_max {z : ℝ → ℝ} {T : ℝ} (az : AbsolutelyContinuousOnInterval z 0 T) :
    AbsolutelyContinuousOnInterval (fun t => max (z t) 0) 0 T :=
  (LipschitzWith.id.max (LipschitzWith.const' (K:=1) (0:ℝ))).comp_absolutelyContinuousOnInterval az

private lemma abs_repr (x : ℝ) : 2*max x 0-x=|x| := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h,abs_of_nonneg h];ring
  · rw [max_eq_right h,abs_of_nonpos h];ring

private lemma abs_gate {z : ℝ → ℝ} {g d t : ℝ} (h : HasDerivAt z d t)
    (hk : DifferentiableAt ℝ (fun t => max (z t) 0) t) (hg : CircleKink.GateAt (z t) g) :
    HasDerivAt (fun t => |z t|) ((2*g-1)*d) t := by
  have a := CircleFlowPath.relu_derivative h hk ⟨hg.1,hg.2.1,hg.2.2.2,hg.2.2.1⟩
  convert (a.const_mul 2).sub h using 1
  · funext s; exact (abs_repr _).symm
  · ring

/-- The marked-face flux primitive for additive velocity errors in both mirrored
characteristics. Gate squares may jump, and the statement includes sticking times.
The right side is at most E T when each velocity error is bounded by E. -/
theorem paired_primitive {T E h : ℝ} (ht : 0≤T) {z v g k u s : ℝ → ℝ}
    (az : AbsolutelyContinuousOnInterval z 0 T) (av : AbsolutelyContinuousOnInterval v 0 T)
    (init : z 0=v 0)
    (pos : ∀ᵐ t, t∈uIcc 0 T → ∃ e : ℝ, |e|≤E ∧ CircleKink.GateAt (z t) (g t) ∧
      HasDerivAt z (u t+s t*g t+e) t)
    (neg : ∀ᵐ t, t∈uIcc 0 T → ∃ e : ℝ, |e|≤E ∧ CircleKink.GateAt (v t) (k t) ∧
      HasDerivAt v (-(u t+s t*k t)+e) t)
    (iu : IntervalIntegrable (fun t => u t+s t*h) volume 0 T)
    (iq : IntervalIntegrable (fun t => CircleKink.projectedFace (u t) (s t)
      (g t+k t-2*h) (g t^2+k t^2-2*h^2)) volume 0 T) :
    |(∫ t in (0:ℝ)..T, CircleKink.projectedFace (u t) (s t) (g t+k t-2*h) (g t^2+k t^2-2*h^2)) -
      ((2*h-1)*(∫ t in (0:ℝ)..T, u t+s t*h)-(|z T|-|v T|)/2)| ≤ E*T := by
  let D := fun t => (|z t|-|v t|)/2
  let q := fun t => CircleKink.projectedFace (u t) (s t) (g t+k t-2*h) (g t^2+k t^2-2*h^2)
  let b := fun t => (2*h-1)*(u t+s t*h)
  have lipAbs : LipschitzWith 1 (fun x : ℝ => |x|) := LipschitzWith.of_dist_le_mul (fun x y => by simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y)
  have aD : AbsolutelyContinuousOnInterval D 0 T := by
    simpa only [D,Function.comp_def,div_eq_inv_mul] using ((lipAbs.comp_absolutelyContinuousOnInterval az).fun_sub
      (lipAbs.comp_absolutelyContinuousOnInterval av)).const_mul (2:ℝ)⁻¹
  have qD : ∀ᵐ t, t∈uIcc 0 T → |q t-b t+deriv D t|≤E := by
    filter_upwards [pos,neg,(ac_max az).ae_differentiableAt,(ac_max av).ae_differentiableAt] with t hp hn hzp hvp hmem
    obtain ⟨ep,bp,gp,dp⟩ := hp hmem
    obtain ⟨en,bn,gn,dn⟩ := hn hmem
    have dd := ((abs_gate dp (hzp hmem) gp).sub (abs_gate dn (hvp hmem) gn)).div_const 2
    rw [show deriv D t=((2*g t-1)*(u t+s t*g t+ep)-(2*k t-1)*(-(u t+s t*k t)+en))/2 from dd.deriv]
    rw [show q t-b t+_ = ((2*g t-1)*ep-(2*k t-1)*en)/2 by dsimp [q,b,CircleKink.projectedFace];ring]
    have ge : |2*g t-1|≤1 := abs_le.mpr ⟨by linarith [gp.1],by linarith [gp.2.1]⟩
    have ke : |2*k t-1|≤1 := abs_le.mpr ⟨by linarith [gn.1],by linarith [gn.2.1]⟩
    have v₁ := mul_le_mul ge bp (abs_nonneg _) zero_le_one
    have v₂ := mul_le_mul ke bn (abs_nonneg _) zero_le_one
    have v₃ := abs_sub ((2*g t-1)*ep) ((2*k t-1)*en)
    rw [abs_mul,abs_mul] at v₃
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have ider := aD.intervalIntegrable_deriv
  have ib : IntervalIntegrable b volume 0 T := iu.const_mul _
  have ii : IntervalIntegrable (fun t => q t-b t+deriv D t) volume 0 T := (iq.sub ib).add ider
  have bound := intervalIntegral.integral_mono_ae_restrict ht ii.abs (intervalIntegrable_const (c:=E)) (by
    rw [EventuallyLE,ae_restrict_iff' measurableSet_Icc]
    filter_upwards [qD] with t hh hm
    exact hh ((uIcc_of_le ht).symm ▸ hm))
  have sabs := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=fun t => q t-b t+deriv D t) ht
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at bound
  have d0 : D 0=0 := by simp [D,init]
  have step := sabs.trans bound
  rw [intervalIntegral.integral_add (iq.sub ib) ider,
    intervalIntegral.integral_sub iq ib,aD.integral_deriv_eq_sub,d0,sub_zero] at step
  simp only [b,intervalIntegral.integral_const_mul] at step
  change |(∫ t in (0:ℝ)..T, q t)-((2*h-1)*(∫ t in (0:ℝ)..T, u t+s t*h)-D T)| ≤ _
  simpa only [sub_sub_eq_add_sub,sub_add_eq_add_sub,mul_comm T E] using step

/-- The actual gate flux of both members of a physical mirrored pair is an
endpoint functional up to the normal velocity error. The measurable gate
selector is shared with the full Cartesian equation. -/
theorem physical_pair_primitive {m N : ℕ} {x : Fin N → Plane} {y : Fin N→ℝ}
    {ε τ T ρ E : ℝ} (he : 0<ε) (hτ : 0<τ) (ht : 0≤T) {z : ℝ→State m}
    (F : IsFlow x y ε τ T z) (i : Fin N) (j k : Fin m)
    (pos : 0 < z 0 (j,0)) (neg : z 0 (k,0) = -z 0 (j,0))
    (seed : ∀ l, pre (z 0) k (x l)=pre (z 0) j (x l))
    (len : CircleTangentDrift.length (z 0) k=CircleTangentDrift.length (z 0) j)
    (hi : CircleStrataDynamics.dot (x i) (x i)=1)
    (hx : ∀ l, CircleTangentDrift.UnitInput (x l))
    (hd : ∀ l, |CircleStrataDynamics.dot (x l) (x i)|≤1)
    (tube : ∀ t∈uIcc 0 T, CircleTangentDrift.Tube ρ (z 0) (z t))
    (out : ∀ l, l≠i → ρ*CircleTangentDrift.length (z 0) j < |pre (z 0) j (x l)|)
    (r₀ : ℝ→Fin N→ℝ) (g : ℝ→Fin N→Fin m→ℝ)
    (sel : ∀ᵐ t, t∈uIcc 0 T →
      (∀ l n, Admissible (pre (z t) n (x l)) (g t l n)) ∧ ∀ p, HasDerivAt (fun s => z s p)
        (velocity τ (fun l => row ε (z t) (x l) (g t l)) (residual x y ε (z t)) p) t)
    (err : ∀ t∈uIcc 0 T, (ρ*CircleTangentDrift.length (z 0) j/z 0 (j,0))*‖residual x y ε (z t)‖+
      ‖residual x y ε (z t)-r₀ t‖ ≤ E) :
    let a := z 0 (j,0)
    let Z := fun n t => pre (z t) n (x i)/(ε*τ*a)
    let g₀ := fun l => CircleTangentDrift.actualGate (pre (z 0) j (x l))
    let h := g₀ i
    let u := fun t => ambient x i g₀ (r₀ t)
    let s := fun t => -r₀ t i/N
    let f := fun t => CircleKink.projectedFace (u t) (s t)
      (g t i j+g t i k-2*h) ((g t i j)^2+(g t i k)^2-2*h^2)
    IntervalIntegrable (fun t => u t+s t*h) volume 0 T → IntervalIntegrable f volume 0 T →
    |(∫ t in (0:ℝ)..T, f t)-((2*h-1)*(∫ t in (0:ℝ)..T, u t+s t*h)-(|Z j T|-|Z k T|)/2)|≤E*T := by
  intro a Z g₀ h u s f iu iq
  have ac (n : Fin m) : AbsolutelyContinuousOnInterval (Z n) 0 T := by
    simpa only [Z,pre,div_eq_inv_mul] using (((F.ac (n,1)).const_mul (x i).1).fun_add
      ((F.ac (n,2)).const_mul (x i).2)).const_mul (ε*τ*a)⁻¹
  have initial : Z j 0=Z k 0 := by dsimp [Z];rw [seed]
  apply paired_primitive ht (ac j) (ac k) initial (g:=fun t => g t i j) (k:=fun t => g t i k) (u:=u) (s:=s) _ _ iu iq
  · filter_upwards [sel] with t ok hm
    obtain ⟨ag,v⟩ := ok hm
    obtain ⟨e,q,d,b⟩ := selected_face_step he hτ i j pos.ne' hi hx hd (tube t hm) out r₀ (g t) ag v
    simp only [abs_of_pos pos,div_self pos.ne',one_mul] at q d b
    exact ⟨e,b.trans (err t hm),q,d⟩
  · filter_upwards [sel] with t ok hm
    obtain ⟨ag,v⟩ := ok hm
    have nonzero : z 0 (k,0)≠0 := by rw [neg];exact neg_ne_zero.mpr pos.ne'
    have out' (l) (hl : l≠i) : ρ*CircleTangentDrift.length (z 0) k < |pre (z 0) k (x l)| := by
      rw [len,seed];exact out l hl
    obtain ⟨e,q,d,b⟩ := selected_face_step he hτ i k nonzero hi hx hd (tube t hm) out' r₀ (g t) ag v
    simp only [neg,abs_neg,abs_of_pos pos,neg_div,div_self pos.ne',neg_one_mul,len,seed] at q d b
    refine ⟨e,b.trans (err t hm),q,?_⟩
    simpa only [Z,u,s,neg_div] using d

end CircleFiniteWidth.ReLUFacePrimitive
