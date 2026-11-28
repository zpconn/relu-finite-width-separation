module
public import MixedTransport
public import ReLUFaceStability
public import KappaRepeller
import all ClarkeKink
import all ThroughSelection
import all FiniteKappaMesh
import all KappaPathTrace
import all KappaLargeGrid
import all MixedTransport
import all KappaGateEnvelope
import all N5RateData
import all NGridIdentification
import all KappaPositive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Geometry of the actual mixed-target characteristics, including the possible
sign changes of their left and right velocities. -/
noncomputable section
public section
open Real Filter Set MeasureTheory CircleFiniteMesh CircleKappa CircleKappaLargeGrid
namespace CircleFiniteWidth.ReLUMixedCoefficient

/-- No node of an odd grid can approach a quarter-turn by less than one
quarter of a grid spacing. The linear lower bound suffices for separation. -/
theorem cosine_gap {N : ℕ} (hn : 0<N) (ho : Odd N) (i : Fin N) :
    1/(N:ℝ) ≤ |cos (angle N i)| := by
  let j := min i.val (N-i.val)
  have n : (0:ℝ)<N := by exact_mod_cast hn
  have hj : 2*j ≤ N := by dsimp [j]; omega
  have ne : 4*j ≠ N := by obtain ⟨k,h⟩ := ho; omega
  have hp : 0≤angle N j := by unfold angle; positivity
  rw [(folded_trig i.isLt).1]
  change 1/(N:ℝ) ≤ |cos (angle N j)|
  have eq : angle N j = 2*π*(j:ℝ)/N := by unfold angle; ring
  rcases lt_or_gt_of_ne ne with h|h
  · have h' : 4*(j:ℝ)+1≤N := by exact_mod_cast (show 4*j+1≤N by omega)
    have hi : angle N j ≤ π/2 := by rw [eq,div_le_iff₀ n]; nlinarith [mul_nonneg (show 0≤(N:ℝ)-4*j by linarith) pi_pos.le]
    apply le_trans _ (le_abs_self _)
    apply le_trans _ (one_sub_mul_le_cos hp hi)
    rw [eq]
    field_simp [pi_ne_zero,n.ne']; nlinarith [mul_nonneg (sub_nonneg.mpr h') pi_pos.le]
  · have h' : (N:ℝ)+1≤4*(j:ℝ) := by exact_mod_cast (show N+1≤4*j by omega)
    have j' : 2*(j:ℝ)≤N := by exact_mod_cast hj
    have hlo : 0≤π-angle N j := by rw [sub_nonneg,eq,div_le_iff₀ n];nlinarith [mul_nonneg (sub_nonneg.mpr j') pi_pos.le]
    have hhi : π-angle N j ≤ π/2 := by rw [eq]; apply sub_le_iff_le_add'.2; rw [←sub_le_iff_le_add, le_div_iff₀ n]; nlinarith [mul_nonneg (show 0≤4*(j:ℝ)-N by linarith) pi_pos.le]
    apply le_trans _ (neg_le_abs _)
    rw [←cos_pi_sub]
    apply le_trans _ (one_sub_mul_le_cos hlo hhi)
    rw [eq]; field_simp [pi_ne_zero,n.ne']; nlinarith [mul_nonneg (sub_nonneg.mpr h') pi_pos.le]

private theorem five_speed_gap (i : Fin 5) (d : Bool) : |cos (angle 5 i)|/(2*5) < |speed 5 i d| := by
  have per (j : Fin 5) : |N5RateData.c j|/(2*5) < |N5RateData.faceC j| := by
    obtain ⟨a,b,c,d⟩ := N5RateData.face_bounds j
    fin_cases j <;> norm_num [N5RateData.cLo,N5RateData.cHi,N5RateData.faceLo,N5RateData.faceHi] at *
      <;> first | rw [abs_of_nonneg (by linarith : 0≤N5RateData.c _)] | rw [abs_of_nonpos (by linarith : N5RateData.c _≤0)]
    all_goals grind [le_abs_self,neg_le_abs]
  obtain ⟨_,co,fo,bo⟩ := n5_geometry i
  cases d
  · rw [co,bo,N5RateData.reverseFaceC_eq,←N5RateData.c_neg i]
    exact per (-i)
  · rw [co,fo]
    exact per i

/-- For odd N ≥ 5, even the weak faces have both late limiting left/right
coefficients strictly on the same side of zero. -/
theorem speed_gap {N : ℕ} (hn : 5≤N) (ho : Odd N) (i : Fin N) (d : Bool) :
    |cos (angle N i)|/(2*(N:ℝ)) < |speed N i d| := by
  by_cases h5 : N=5
  · subst N; exact five_speed_gap i d
  have h7 : 7≤N := by obtain ⟨k,hk⟩ := ho; omega
  have n : (7:ℝ)≤N := by exact_mod_cast h7
  have np : 0<(N:ℝ) := by linarith
  have ht : π/N<π/6 := by apply (div_lt_div_iff₀ np (by norm_num)).2; nlinarith [mul_nonneg (sub_nonneg.mpr n) pi_pos.le,pi_pos]
  have tanpos := tan_nonneg_of_nonneg_of_le_pi_div_two (show 0≤π/N by positivity) (show π/N ≤ π/2 by linarith [pi_pos])
  have tanlt := tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) (show π/6 < π/2 by linarith [pi_pos]) ht
  rw [tan_pi_div_six] at tanlt
  have ts : tan (π/N)<2/3 := tanlt.trans (by rw [div_lt_div_iff₀ (sqrt_pos.mpr (by norm_num)) (by norm_num)]; nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3),sqrt_nonneg 3])
  let c := cos (angle N i)
  let e := (if d then (1:ℝ) else -1)*sin (angle N i)*tan (π/N)/N
  have ew : |e| ≤ tan (π/N)/N := by
    dsimp [e];rw [abs_div,abs_mul,abs_mul,abs_of_nonneg tanpos,abs_of_pos np]
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,abs_neg,abs_one,one_mul]
      <;> exact div_le_div_of_nonneg_right (mul_le_of_le_one_left tanpos (abs_sin_le_one _)) np.le
  have cg : 1/(N:ℝ) ≤ |c| := cosine_gap (by omega) ho i
  have wc : tan (π/N)/(N:ℝ) < |c| *(1-2/(N:ℝ)) := by
    have mm := mul_le_mul_of_nonneg_right cg (show 0≤1-2/(N:ℝ) by rw [sub_nonneg,div_le_one np];linarith)
    apply lt_of_lt_of_le _ mm
    rw [one_div,inv_mul_eq_div,div_lt_div_iff_of_pos_right np]
    have ht' : 2/(N:ℝ) ≤ 1/3 := by rw [div_le_iff₀ np]; linarith
    linarith
  change |c|/(2*(N:ℝ)) < |(c+e)/4|
  rw [abs_div]; norm_num
  have rev := abs_sub_abs_le_abs_sub c (c+e)
  rw [show c-(c+e) = -e by ring,abs_neg] at rev
  have v := ew.trans_lt wc
  rw [show |c|/(2*(N:ℝ))= (|c| * (2/(N:ℝ)))/4 by ring]
  nlinarith only [rev,v]

/-- With the tangential velocity oriented to the right, the right-hand side speed
is always positive. The remaining speed has the sign of a nondecreasing scalar
when the constant mode decays at least as fast as the cosine mode. -/
def switchFunction (N a b c C t : ℝ) := 2*N*C-c-decay (a-b) t

theorem left_factor {N : ℝ} (hn : 0<N) (a b c C t : ℝ) :
    leftV N a b c C t = decay b t/(2*N)*switchFunction N a b c C t := by
  have e : decay a t = decay b t*decay (a-b) t := by unfold decay; rw [←exp_add]; congr 1; ring
  rw [leftV,selfVelocity,e,switchFunction]; field_simp; ring

theorem right_factor {N : ℝ} (hn : 0<N) (a b c C t : ℝ) :
    rightV N a b c C t = decay b t/(2*N)*(2*N*C+c+decay (a-b) t) := by
  have e : decay a t = decay b t*decay (a-b) t := by unfold decay; rw [←exp_add]; congr 1; ring
  rw [rightV,selfVelocity,e]; field_simp; ring

theorem right_positive {N C c : ℝ} (hn : 0<N) (gap : |c|/(2*N) < C) (a b t : ℝ) :
    0 < rightV N a b c C t := by
  rw [right_factor hn]; apply mul_pos (div_pos (exp_pos _) (by positivity))
  have hc := lt_of_le_of_lt (neg_le_abs c) ((div_lt_iff₀ (by positivity : 0<2*N)).mp gap)
  linarith [show 0<decay (a-b) t from exp_pos _,mul_comm C (2*N)]

theorem switch_mono {a b : ℝ} (h : b≤a) (N c C : ℝ) : Monotone (switchFunction N a b c C) := by
  intro x y hxy
  unfold switchFunction decay
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxy)]

/-- On each compact horizon the entire initial interval has the repelling/attracting
configuration and the open remaining interval has strict through-flow. Empty phases
are permitted, including the globally stationary left-hand velocity. -/
theorem one_switch {N a b c C T : ℝ} (hn : 0<N) (hba : b≤a) (ht : 0≤T) :
    ∃ s∈Icc 0 T, (∀ t∈Ioo 0 s, leftV N a b c C t ≤ 0) ∧
      (∀ t∈Ioo s T, 0<leftV N a b c C t) := by
  let F := switchFunction N a b c C
  have hm : Monotone F := switch_mono hba N c C
  have eq (t : ℝ) : leftV N a b c C t = decay b t/(2*N)*F t := left_factor hn a b c C t
  have scale (t : ℝ) : 0<decay b t/(2*N) := div_pos (exp_pos _) (by positivity)
  by_cases lo : 0<F 0
  · refine ⟨0,⟨le_rfl,ht⟩,fun _ h => (lt_asymm h.1 h.2).elim,fun t h => ?_⟩
    rw [eq];exact mul_pos (scale t) (lo.trans_le (hm h.1.le))
  let S := {t : ℝ | t∈Icc 0 T ∧ F t≤0}
  have ne : S.Nonempty := ⟨0,⟨le_rfl,ht⟩,le_of_not_gt lo⟩
  have bdd : BddAbove S := ⟨T,fun _ h => h.1.2⟩
  have u0 : 0 ≤ sSup S := le_csSup bdd ⟨⟨le_rfl,ht⟩,le_of_not_gt lo⟩
  refine ⟨sSup S,⟨u0,csSup_le ne (fun _ h => h.1.2)⟩,?_,?_⟩
  · intro t h
    rw [eq]; apply mul_nonpos_of_nonneg_of_nonpos (scale t).le
    obtain ⟨v,hv,htv⟩ := exists_lt_of_lt_csSup ne h.2
    exact (hm htv.le).trans hv.2
  · intro t h
    rw [eq]; apply mul_pos (scale t)
    by_contra! bad
    exact (not_lt_of_ge (le_csSup bdd (show t∈S from ⟨⟨u0.trans h.1.le,h.2.le⟩,bad⟩))) h.1

theorem opposite_orientation (N a b c C t : ℝ) :
    leftV N a b c (-C) t = -rightV N a b c C t ∧
    rightV N a b c (-C) t = -leftV N a b c C t := by simp only [leftV,rightV]; constructor <;> ring

/-- The only possible common-zero faces on odd mixed-target grids have N=3. -/
theorem no_common_zero {N : ℕ} (hn : 5≤N) (ho : Odd N) (i : Fin N) (d : Bool) (a b t : ℝ) :
    ¬ (leftV N a b (cos (angle N i)) (speed N i d) t=0 ∧
      rightV N a b (cos (angle N i)) (speed N i d) t=0) := by
  have gap := speed_gap hn ho i d
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have ne : speed N i d ≠ 0 := abs_pos.mp ((div_nonneg (abs_nonneg _) (by positivity)).trans_lt gap)
  rintro ⟨h,g⟩
  unfold leftV at h
  unfold rightV at g
  exact (mul_ne_zero ne (show decay b t ≠ 0 from (exp_pos _).ne')) (by linarith only [h,g])

open CircleKink CircleThroughSelection CircleReLUFaceStability

private theorem on_interior {a b : ℝ} : ∀ᵐ t ∂volume.restrict (Ioc a b), t∈Ioo a b := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (μ:=volume) (volume.ae_ne b)] with t ht hn
  exact ⟨ht.1,lt_of_le_of_ne ht.2 hn⟩

private theorem repelling_unique {l r X Y G H : ℝ → ℝ} {T : ℝ} (ht : 0≤T)
    (rep : ∀ t∈Ioo 0 T, l t≤0 ∧ 0≤r t) (x : Characteristic l r X G) (y : Characteristic l r Y H)
    (ini : X 0=Y 0) (nz : X 0≠0) : X T=Y T := by
  have keep (s : ℝ) (hs : s∈Icc 0 T) {Z V : ℝ → ℝ} (z : Characteristic l r Z V) :=
    repeller_preserves hs.1 (z.ac 0 s le_rfl hs.1) (by
      filter_upwards [on_interior (a:=0) (b:=s),z.ode 0 s le_rfl hs.1] with t hu h
      exact ⟨(rep t ⟨hu.1,hu.2.trans_le hs.2⟩).1,(rep t ⟨hu.1,hu.2.trans_le hs.2⟩).2,h⟩)
  have de : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv X t=deriv Y t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,x.ode 0 T le_rfl ht,y.ode 0 T le_rfl ht] with t hu hX hY
    rw [hX.2.deriv,hY.2.deriv]
    have a := keep t (Ioc_subset_Icc_self hu) x
    have b := keep t (Ioc_subset_Icc_self hu) y
    rcases lt_or_gt_of_ne nz with n|n
    · rw [hX.1.2.2.1 (a.1 n),hY.1.2.2.1 (b.1 (ini ▸ n))]
    · rw [hX.1.2.2.2 (a.2 n),hY.1.2.2.2 (b.2 (ini ▸ n))]
  have eq := integral_congr_ae de
  rw [←intervalIntegral.integral_of_le ht,←intervalIntegral.integral_of_le ht,
    (x.ac 0 T le_rfl ht).integral_deriv_eq_sub,(y.ac 0 T le_rfl ht).integral_deriv_eq_sub,ini] at eq
  linarith

private theorem positive_unique {N a b c C T : ℝ} (hn : 0<N) (hba : b≤a) (gap : |c|/(2*N)<C)
    (ht : 0≤T) {X Y G H : ℝ → ℝ} (x : Characteristic (leftV N a b c C) (rightV N a b c C) X G)
    (y : Characteristic (leftV N a b c C) (rightV N a b c C) Y H) (ini : X 0=Y 0) (nz : X 0≠0) : X T=Y T := by
  obtain ⟨s,hs,before,after⟩ := one_switch (a:=a) (b:=b) (c:=c) (C:=C) hn hba ht
  have e := repelling_unique hs.1 (fun t h => ⟨before t h,(right_positive hn gap a b t).le⟩) x y ini nz
  refine through_unique hs.2 (by unfold leftV selfVelocity decay;fun_prop) (by unfold rightV selfVelocity decay;fun_prop)
    (.inl ?_) (of_characteristic x hs.1 hs.2) (of_characteristic y hs.1 hs.2) e
  exact (on_interior (a:=s) (b:=T)).mono (fun u hu => after u hu)

private theorem negative_unique {N a b c C T : ℝ} (hn : 0<N) (gap : |c|/(2*N)<C) (ht : 0≤T)
    {X Y G H : ℝ → ℝ}
    (x : Characteristic (fun t => -leftV N a b c C t) (fun t => -rightV N a b c C t) X G)
    (y : Characteristic (fun t => -leftV N a b c C t) (fun t => -rightV N a b c C t) Y H)
    (ini : X 0=Y 0) : X T=Y T := by
  apply through_unique ht (by unfold leftV selfVelocity decay;fun_prop) (by unfold rightV selfVelocity decay;fun_prop)
    (.inr (ae_of_all _ (fun t => neg_neg_of_pos (right_positive hn gap a b t))))
    (of_characteristic x le_rfl ht) (of_characteristic y le_rfl ht) ini

private theorem reflect_characteristic {l r X G : ℝ → ℝ} (h : Characteristic l r X G) :
    Characteristic (fun u => -r u) (fun u => -l u) (fun u => -X u) (fun u => 1-G u) := by
  refine ⟨fun a b ha hab => (h.ac a b ha hab).neg,?_⟩
  intro a b ha hab
  filter_upwards [h.ode a b ha hab] with t ht
  exact ⟨reflected_gate ht.1,ht.2.neg.congr_deriv (by unfold normalVelocity;ring)⟩

/-- All admissible trajectories on each N≥5 face agree in position. The single
initial label exactly on the interface is omitted. No regular-face hypothesis or
gate rule at later contact times is required. -/
theorem positions_unique {N a b c C T z : ℝ} (hn : 0<N) (ba : b≤a) (gap : |c|/(2*N) < |C|)
    (f g : PathFamily N a b c C) (ht : 0≤T) (hz : z≠0) :
    f.xp z T=g.xp z T ∧ f.xm z T=g.xm z T := by
  have ip := (f.xp0 z).trans (g.xp0 z).symm
  have im := (f.xm0 z).trans (g.xm0 z).symm
  rcases le_or_gt 0 C with h|h
  · rw [abs_of_nonneg h] at gap
    exact ⟨positive_unique hn ba gap ht (f.pos z) (g.pos z) ip (by rw [f.xp0];exact hz),
      negative_unique hn gap ht (f.neg z) (g.neg z) im⟩
  · rw [abs_of_neg h] at gap
    have le : leftV N a b c (-C)=fun t => -rightV N a b c C t := funext fun t => (opposite_orientation N a b c C t).1
    have re : rightV N a b c (-C)=fun t => -leftV N a b c C t := funext fun t => (opposite_orientation N a b c C t).2
    have xp (p : PathFamily N a b c C) : Characteristic (leftV N a b c (-C)) (rightV N a b c (-C))
        (fun t => -p.xp z t) (fun t => 1-p.gp t z) := by rw [le,re]; exact reflect_characteristic (p.pos z)
    have xm (p : PathFamily N a b c C) : Characteristic (fun t => -leftV N a b c (-C) t) (fun t => -rightV N a b c (-C) t)
        (fun t => -p.xm z t) (fun t => 1-p.gm t z) := by simpa only [le,re,neg_neg] using! reflect_characteristic (p.neg z)
    exact ⟨neg_inj.mp (positive_unique hn ba gap ht (xp f) (xp g) (congrArg Neg.neg ip) (by simp [f.xp0,hz])),
      neg_inj.mp (negative_unique hn gap ht (xm f) (xm g) (congrArg Neg.neg im))⟩

theorem cosine_gt_neg_one {N : ℕ} (ho : Odd N) (i : Fin N) : -1<cos (angle N i) := by
  let j := min i.val (N-i.val)
  have hj : 2*j<N := by obtain ⟨k,h⟩ := ho; dsimp [j]; omega
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  rw [(folded_trig i.isLt).1,←cos_pi]
  change cos π < cos (angle N j)
  apply cos_lt_cos_of_nonneg_of_le_pi (by unfold angle; positivity) le_rfl
  have h' : 2*(j:ℝ)<N := by exact_mod_cast hj
  unfold angle; rw [div_mul_eq_mul_div,div_lt_iff₀ hn];nlinarith [mul_pos (sub_pos.mpr h') pi_pos]

theorem self_ne_ae {N a b c : ℝ} (hn : N≠0) (hc : c≠ -1) :
    ∀ᵐ t : ℝ, selfVelocity N a b c t≠0 := by
  have zero (t : ℝ) (ht : selfVelocity N a b c t=0) : decay (a-b) t= -c := by
    have e : decay a t = decay b t*decay (a-b) t := by unfold decay; rw [←exp_add]; congr 1; ring
    rw [selfVelocity,div_eq_zero_iff] at ht
    have k := ht.resolve_right hn
    rw [e] at k
    have eq : decay b t*(decay (a-b) t+c)=0 := by linarith only [k,mul_comm c (decay b t)]
    linarith [(mul_eq_zero.mp eq).resolve_left (exp_pos _).ne']
  have sub : {t | selfVelocity N a b c t=0}.Subsingleton := by
    intro x hx y hy
    have eq := (zero x hx).trans (zero y hy).symm
    by_cases h : a=b
    · subst a; simp [decay] at eq
      have d := zero x hx
      simp [decay] at d
      exact (hc (by linarith)).elim
    · have k := exp_injective eq
      change -(a-b)*x= -(a-b)*y at k
      exact mul_left_cancel₀ (neg_ne_zero.mpr (sub_ne_zero.mpr h)) k
  exact sub.countable.ae_notMem volume

private theorem gate_eq_on {l r X Y G H : ℝ→ℝ} {T : ℝ} (ht : 0≤T)
    (x : Characteristic l r X G) (y : Characteristic l r Y H)
    (pos : EqOn X Y (Icc 0 T)) (nd : ∀ᵐ t : ℝ, l t≠r t) :
    G =ᵐ[volume.restrict (Ioc 0 T)] H := by
  filter_upwards [on_interior (a:=0) (b:=T),x.ode 0 T le_rfl ht,y.ode 0 T le_rfl ht,
    ae_restrict_of_ae (μ:=volume) nd] with t hu hx hy hn
  have eq := hx.2.unique (hy.2.congr_of_eventuallyEq (pos.eventuallyEq_of_mem
    (mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Icc_self)))
  unfold normalVelocity at eq
  have e : (G t-H t)*(l t-r t)=0 := by linarith only [eq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hn))

open CircleKappaGate in
theorem flux_equal_window {N a b c C T : ℝ} (hn : N≠0) (hc : c≠ -1) (ht : 0≤T)
    (f g : PathFamily N a b c C)
    (pos : ∀ᵐ z : ℝ, EqOn (f.xp z) (g.xp z) (Icc 0 T) ∧ EqOn (f.xm z) (g.xm z) (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      projected (C*decay b t) (selfVelocity N a b c t) (f.gp t) (f.gm t)=
      projected (C*decay b t) (selfVelocity N a b c t) (g.gp t) (g.gm t) := by
  have nd : ∀ᵐ t : ℝ, leftV N a b c C t≠rightV N a b c C t := by
    filter_upwards [self_ne_ae (a:=a) (b:=b) hn hc] with t h
    unfold leftV rightV; intro eq; apply h; linarith
  have gates : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ z : ℝ,
      f.gp t z=g.gp t z ∧ f.gm t z=g.gm t z := by
    apply (Measure.ae_ae_comm (p:=fun z t => f.gp t z=g.gp t z ∧ f.gm t z=g.gm t z)
      ((measurableSet_eq_fun (f.gp_meas.comp measurable_swap) (g.gp_meas.comp measurable_swap)).inter
        (measurableSet_eq_fun (f.gm_meas.comp measurable_swap) (g.gm_meas.comp measurable_swap)))).1
    filter_upwards [pos] with z hz
    exact (gate_eq_on ht (f.pos z) (g.pos z) hz.1 nd).and
      (gate_eq_on ht (f.neg z) (g.neg z) hz.2 (nd.mono (fun _ h => fun e => h (neg_inj.mp e))))
  filter_upwards [gates] with t he
  have D_eq (p : ℕ) : D p (f.gp t) (f.gm t)=D p (g.gp t) (g.gm t) := by
    apply integral_congr_ae;filter_upwards [he] with z hz; simp only [traceDensity,hz.1,hz.2]
  simp only [projected,D_eq]

theorem eq_ae_positive {F G : ℝ→ℝ} (h : ∀ n : ℕ, F =ᵐ[volume.restrict (Ioc 0 (n:ℝ))] G) :
    F =ᵐ[volume.restrict (Ioi 0)] G := by
  rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ioi]
  have a (n : ℕ) : ∀ᵐ t : ℝ, t∈Ioc 0 (n:ℝ) → F t=G t :=
    (ae_restrict_iff' measurableSet_Ioc).1 (h n)
  filter_upwards [ae_all_iff.mpr a] with t ht h0
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact ht n ⟨h0,hn⟩

theorem rate_order {N : ℕ} (hn : 5≤N) (ho : Odd N) :
    (0<rate1 N (1/2) ∧ rate1 N (1/2)≤rate0 N (1/2)) ∧
    (0<rate1 N 2 ∧ rate1 N 2≤rate0 N 2) := by
  by_cases h : 99≤N
  · exact large_rate_order h
  by_cases m : 7≤N
  · exact CircleFiniteCertificate.finite_mesh_rate_order m (by omega) ho
  have n : N=5 := by obtain ⟨k,hk⟩ := ho;omega
  subst N
  rw [(n5_rates _).1,(n5_rates _).2,(n5_rates _).1,(n5_rates _).2]
  obtain ⟨a,_,b,c,_⟩ := N5RateData.slow_bounds
  obtain ⟨d,_,e,f,_⟩ := N5RateData.fast_bounds
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem coefficient_congr {N : ℕ} {τ : ℝ} (f g : MeshPaths N τ)
    (h : ∀ i d, nodeFlux f i d =ᵐ[volume.restrict (Ioi 0)] nodeFlux g i d) :
    physicalCoefficient f=physicalCoefficient g := by
  unfold physicalCoefficient
  congr 1
  funext d
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => h i d)] with t ht
  exact Finset.sum_congr rfl (fun i _ => ht i)

/-- On every odd grid of at least five nodes the physical face coefficient
is independent of every measurable Clarke selection, including weak faces. -/
theorem coefficient_unique {N : ℕ} (hn : 5≤N) (ho : Odd N) {τ : ℝ}
    (ord : rate1 N τ≤rate0 N τ) (f g : MeshPaths N τ) : physicalCoefficient f=physicalCoefficient g := by
  have n : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  apply coefficient_congr;intro i d
  apply eq_ae_positive;intro T
  apply flux_equal_window n.ne' (cosine_gt_neg_one ho i).ne' (Nat.cast_nonneg T)
  filter_upwards [volume.ae_ne (0:ℝ)] with z hz
  have k (s : ℝ) (hs : s∈Icc 0 (T:ℝ)) :=
    positions_unique n ord (speed_gap hn ho i d) (f i d) (g i d) hs.1 hz
  exact ⟨fun s hs => (k s hs).1, fun s hs => (k s hs).2⟩

end CircleFiniteWidth.ReLUMixedCoefficient
