/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.InducedResistanceDosing
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Maximum principle before the critical line

Greene, Sanchez-Tapia and Sontag's maximum principle for the time-optimal dosing problem of
`Domains.Biology.CancerGenomics.InducedResistanceDosing`, before the first contact with the critical
line `x₁ + x₂ = V_c`: on `[0, t₁ - δ]` a time-optimal pair `(x, u)` carries an extremal lift
`(p₀, p)` of the unconstrained maximum principle.

On `[0, b]` with `b = t₁ - δ` the tumour volume stays below `V_c` by a uniform margin. The
dynamics are affine in the dose and the doses form a convex set, so convex variations of the dose
together with a uniform rescaling of time give a convex cone of first-order endpoint
displacements, which pairing with adjoint solutions computes. If the cone of dose variations
contained the reversed time direction in its interior, an approximately linear endpoint map
(`ApproximatesLinearOn`) would give an admissible dose that reaches `x(b)` strictly after time
`b`, and appending the optimal tail would beat the optimal failure time. A separating covector
therefore exists and gives the terminal value of the adjoint. The dose minimizes the Hamiltonian
almost everywhere on `[0, b]`. Constancy of the minimized Hamiltonian along an autonomous extremal
gives a multiplier `p₀ ≥ 0` for which the Hamiltonian along the dose vanishes almost everywhere
on that interval.

## References

* J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
  resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
  <https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, Theorem 1, and Section 4.2, Theorem 6.
-/

open Filter MeasureTheory Set Domains.Biology.CancerGenomics.InducedResistanceDosing
open scoped NNReal

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.InducedResistanceDosingWanted

private theorem exists_uniform_volume_slack {P : Params} {x : ℝ → ℝ × ℝ}
    (hx : ContinuousOn x (Ici 0)) {b t₁ : ℝ} (hb : 0 ≤ b) (hbt : b < t₁)
    (hbefore : ∀ t ∈ Ico 0 t₁, tumourVolume (x t) < P.Vc) :
    ∃ η > 0, ∀ t ∈ Icc 0 b, tumourVolume (x t) + η ≤ P.Vc := by
  have hc : ContinuousOn (fun t => tumourVolume (x t)) (Icc 0 b) :=
    (hx.fst.add hx.snd).mono Icc_subset_Ici_self
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb) hc
  have ha' := hbefore a ⟨ha.1, ha.2.trans_lt hbt⟩
  refine ⟨P.Vc - tumourVolume (x a), sub_pos.mpr ha', fun t ht => ?_⟩
  have := hmax ht
  dsimp at this
  linarith

private theorem first_contact_le_failure {P : Params} {x₀ : ℝ × ℝ} {u : ℝ → ℝ}
    {x : ℝ → ℝ × ℝ} {T t₁ : ℝ} (hopt : IsTimeOptimal P x₀ u x T)
    (hc : tumourVolume (x t₁) = P.Vc)
    (hbefore : ∀ t ∈ Ico 0 t₁, tumourVolume (x t) < P.Vc) : t₁ ≤ T := by
  apply hopt.le u x t₁ hopt.admissible hopt.trajectory hopt.init
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · exact (hbefore t ⟨ht.1, h⟩).le
  · exact hc.le

private theorem intervalIntegrable_dose {P : Params} {u : ℝ → ℝ} (hu : IsAdmissible P u)
    (a b : ℝ) : IntervalIntegrable u volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := P.M) measure_Ioc_lt_top.ne
    hu.measurable.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hu.mem_Icc t).1]
  exact (hu.mem_Icc t).2

private def componentRate (f g : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  f (x t) + u t * g (x t)

private theorem intervalIntegrable_componentRate {P : Params} {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hu : IsAdmissible P u)
    {a b : ℝ} (hx : ContinuousOn x (uIcc a b)) :
    IntervalIntegrable (componentRate f g u x) volume a b :=
  (hf.comp_continuousOn hx).intervalIntegrable.add <|
    (intervalIntegrable_dose hu a b).mul_continuousOn (hg.comp_continuousOn hx)

private theorem concatenate_component {P : Params} {x y : ℝ → ℝ × ℝ} {u v : ℝ → ℝ}
    {S b : ℝ} (hS : 0 ≤ S) (hb : 0 ≤ b) (hjoin : y S = x b)
    {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (p : ℝ × ℝ → ℝ)
    (hx : ∀ t, 0 ≤ t → p (x t) = p (x 0) + ∫ s in (0 : ℝ)..t, componentRate f g u x s)
    (hy : ∀ t ∈ Icc 0 S, p (y t) = p (y 0) + ∫ s in (0 : ℝ)..t, componentRate f g v y s)
    (hxc : ContinuousOn x (Ici 0)) (hu : IsAdmissible P u)
    (hwc : ContinuousOn (fun t => if t ≤ S then y t else x (t + (b - S))) (Ici 0))
    (hw : IsAdmissible P (fun t => if t ≤ S then v t else u (t + (b - S)))) :
    ∀ t, 0 ≤ t →
      p (if t ≤ S then y t else x (t + (b - S))) = p (y 0) +
        ∫ s in (0 : ℝ)..t, componentRate f g (fun t => if t ≤ S then v t else u (t + (b - S)))
          (fun t => if t ≤ S then y t else x (t + (b - S))) s := by
  intro t ht
  let shift := b - S
  let R := componentRate f g (fun t => if t ≤ S then v t else u (t + shift))
    (fun t => if t ≤ S then y t else x (t + shift))
  change p (if t ≤ S then y t else x (t + shift)) = p (y 0) + ∫ s in (0 : ℝ)..t, R s
  have hleft {a : ℝ} (ha : 0 ≤ a) (haS : a ≤ S) :
      (∫ s in (0 : ℝ)..a, R s) = ∫ s in (0 : ℝ)..a, componentRate f g v y s :=
    intervalIntegral.integral_congr_Ioo_of_le ha fun s hs => by
      simp only [R, componentRate, ite_eq_left (hs.2.le.trans haS)]
  by_cases htS : t ≤ S
  · rw [ite_eq_left htS, hleft ht htS]
    exact hy t ⟨ht, htS⟩
  have hSt := le_of_not_ge htS
  have hshift : S + shift = b := by dsimp [shift]; ring
  have htshift : b ≤ t + shift := by linarith
  have hint₀ {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
      IntervalIntegrable R volume a c := intervalIntegrable_componentRate hf hg hw
        (hwc.mono (by rw [uIcc_of_le hac]; exact fun s hs => ha.trans hs.1))
  have hint₁ {a : ℝ} (ha : 0 ≤ a) :
      IntervalIntegrable (componentRate f g u x) volume 0 a :=
    intervalIntegrable_componentRate hf hg hu
      (hxc.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Ici_self))
  have hright : (∫ s in S..t, R s) = ∫ s in b..t + shift, componentRate f g u x s := by
    calc
      _ = ∫ s in S..t, componentRate f g u x (s + shift) :=
        intervalIntegral.integral_congr_Ioo_of_le hSt fun s hs => by
          simp only [R, componentRate, ite_eq_right hs.1.not_ge]
      _ = _ := by rw [intervalIntegral.integral_comp_add_right, hshift]
  rw [ite_eq_right htS, ← intervalIntegral.integral_add_adjacent_intervals (hint₀ le_rfl hS)
    (hint₀ hS hSt), hleft hS le_rfl, hright]
  have hdiff := intervalIntegral.integral_interval_sub_left (hint₁ (hb.trans htshift)) (hint₁ hb)
  have hstart := hy S ⟨hS, le_rfl⟩
  rw [hjoin, hx b hb] at hstart
  rw [hx (t + shift) (hb.trans htshift)]
  linarith

-- An admissible prefix that reaches the same state can inherit the entire optimal tail.
private theorem prefix_time_upper_bound {P : Params} {x₀ : ℝ × ℝ} {u v : ℝ → ℝ}
    {x y : ℝ → ℝ × ℝ} {T b S : ℝ} (hopt : IsTimeOptimal P x₀ u x T)
    (hb : b ∈ Icc 0 T) (hS : 0 ≤ S) (hv : IsAdmissible P v)
    (hyc : ContinuousOn y (Icc 0 S)) (hy₀ : y 0 = x₀) (hjoin : y S = x b)
    (hy₁ : ∀ t ∈ Icc 0 S,
      (y t).1 = (y 0).1 + ∫ s in (0 : ℝ)..t,
        ((drift P (y s)).1 + v s * (doseField P (y s)).1))
    (hy₂ : ∀ t ∈ Icc 0 S,
      (y t).2 = (y 0).2 + ∫ s in (0 : ℝ)..t,
        ((drift P (y s)).2 + v s * (doseField P (y s)).2))
    (hyb : IsBelowCritical P y S) : S ≤ b := by
  let w := fun t => if t ≤ S then v t else u (t + (b - S))
  let z := fun t => if t ≤ S then y t else x (t + (b - S))
  have hw : IsAdmissible P w := by
    refine ⟨hv.measurable.piecewise measurableSet_Iic
      (hopt.admissible.measurable.comp (by fun_prop)), fun t => ?_⟩
    dsimp [w]
    split_ifs
    · exact hv.mem_Icc t
    · exact hopt.admissible.mem_Icc _
  have hzc : ContinuousOn z (Ici 0) := by
    apply ContinuousOn.if
    · intro a ha
      have ha' : a ∈ frontier (Iic S) := ha.2
      rw [frontier_Iic, mem_singleton_iff] at ha'
      subst a
      convert hjoin using 2
      ring
    · change ContinuousOn y (Ici 0 ∩ closure (Iic S))
      rw [closure_Iic]
      exact hyc.mono fun _ h => ⟨h.1, h.2⟩
    · change ContinuousOn (fun t => x (t + (b - S))) (Ici 0 ∩ closure (Iic S)ᶜ)
      rw [compl_Iic, closure_Ioi]
      exact hopt.trajectory.continuousOn.comp (by fun_prop) fun t ht => by
        change 0 ≤ t + (b - S)
        have h : S ≤ t := ht.2
        linarith [hb.1]
  have htraj : IsTrajectory P w z := by
    refine ⟨hzc, ?_, ?_⟩
    · simpa only [z, w, ite_eq_left hS, componentRate] using
        concatenate_component hS hb.1 hjoin (f := fun q => (drift P q).1)
          (g := fun q => (doseField P q).1) (by unfold drift; fun_prop)
          (by unfold doseField; fun_prop) Prod.fst hopt.trajectory.fst_eq hy₁
          hopt.trajectory.continuousOn hopt.admissible hzc hw
    · simpa only [z, w, ite_eq_left hS, componentRate] using
        concatenate_component hS hb.1 hjoin (f := fun q => (drift P q).2)
          (g := fun q => (doseField P q).2) (by unfold drift; fun_prop)
          (by unfold doseField; fun_prop) Prod.snd hopt.trajectory.snd_eq hy₂
          hopt.trajectory.continuousOn hopt.admissible hzc hw
  have hz₀ : z 0 = x₀ := by simpa only [z, ite_eq_left hS] using hy₀
  have hzbelow : IsBelowCritical P z (S + (T - b)) := by
    intro t ht
    by_cases htS : t ≤ S
    · simpa only [z, ite_eq_left htS] using hyb t ⟨ht.1, htS⟩
    · have hSt := le_of_not_ge htS
      simpa only [z, ite_eq_right htS] using hopt.belowCritical (t + (b - S))
        ⟨by linarith [hb.1], by linarith [ht.2]⟩
  linarith [hopt.le w z _ hw htraj hz₀ hzbelow]

private theorem prefix_cannot_reach_earlier_state {P : Params} {x₀ : ℝ × ℝ}
    {u v : ℝ → ℝ} {x y : ℝ → ℝ × ℝ} {T b a : ℝ} (hopt : IsTimeOptimal P x₀ u x T)
    (ha : a ∈ Icc 0 T) (hab : a < b) (hv : IsAdmissible P v)
    (hyc : ContinuousOn y (Icc 0 b)) (hy₀ : y 0 = x₀)
    (hy₁ : ∀ t ∈ Icc 0 b,
      (y t).1 = (y 0).1 + ∫ s in (0 : ℝ)..t,
        ((drift P (y s)).1 + v s * (doseField P (y s)).1))
    (hy₂ : ∀ t ∈ Icc 0 b,
      (y t).2 = (y 0).2 + ∫ s in (0 : ℝ)..t,
        ((drift P (y s)).2 + v s * (doseField P (y s)).2))
    (hyb : IsBelowCritical P y b) : y b ≠ x a := by
  intro hjoin
  exact hab.not_ge (prefix_time_upper_bound hopt ha (ha.1.trans hab.le) hv
    hyc hy₀ hjoin hy₁ hy₂ hyb)

-- Exponentially weighting the path gives a contraction on the whole interval.
private theorem exists_integral_solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    (z : E) {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (F t))
    (hI : ∀ y : C(ℝ, E), IntervalIntegrable (fun t => F t (y t)) volume a b) :
    ∃ y : ℝ → E, ContinuousOn y (Icc a b) ∧
      ∀ t ∈ Icc a b, y t = z + ∫ s in a..t, F s (y s) := by
  let k : ℝ := (K : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  let r : ℝ≥0 := ⟨(K : ℝ) / k, div_nonneg K.coe_nonneg hk.le⟩
  have hr : r < 1 := by
    change (K : ℝ) / k < 1
    rw [div_lt_one hk]
    dsimp [k]
    linarith
  let weight (y : C(Icc a b, E)) : C(ℝ, E) :=
    ⟨fun s => Real.exp (k * s) • y (projIcc a b hab s), by fun_prop⟩
  let Φ (y : C(Icc a b, E)) : C(Icc a b, E) :=
    ⟨fun t => Real.exp (-k * t.1) • (z + ∫ s in a..t.1, F s (weight y s)), by
      have hcont := intervalIntegral.continuousOn_primitive_interval' (hI (weight y)) left_mem_uIcc
      rw [uIcc_of_le hab] at hcont
      exact (by fun_prop : Continuous (fun t : Icc a b => Real.exp (-k * t.1))).smul
        (continuous_const.add (continuousOn_iff_continuous_domRestrict.mp hcont))⟩
  have hΦ : ContractingWith r Φ := by
    refine ⟨hr, LipschitzWith.of_dist_le_mul fun y w => ?_⟩
    rw [ContinuousMap.dist_le (mul_nonneg r.coe_nonneg dist_nonneg)]
    intro t
    simp only [Φ, ContinuousMap.coe_mk, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hint (v : C(Icc a b, E)) :
        IntervalIntegrable (fun s => F s (weight v s)) volume a t.1 :=
      (hI (weight v)).mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le t.2.1]
        exact Icc_subset_Icc_right t.2.2)
    rw [← intervalIntegral.integral_sub (hint y) (hint w)]
    have hbound : ‖∫ s in a..t.1, (F s (weight y s) - F s (weight w s))‖ ≤
        ∫ s in a..t.1, (K : ℝ) * ‖y - w‖ * Real.exp (k * s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 (ae_of_all _ fun s hs => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have h := (hL s hs').dist_le_mul (weight y s) (weight w s)
      rw [dist_eq_norm] at h
      refine h.trans ?_
      simp only [weight, ContinuousMap.coe_mk, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hyw := (y - w).norm_coe_le_norm (projIcc a b hab s)
      simpa only [ContinuousMap.sub_apply, mul_left_comm (K : ℝ), mul_comm ‖y - w‖ _,
        mul_assoc] using
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hyw (Real.exp_pos (k * s)).le) K.coe_nonneg
    have hexp : (∫ s in a..t.1, Real.exp (k * s)) =
        k⁻¹ * (Real.exp (k * t.1) - Real.exp (k * a)) := by
      rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) hk.ne', integral_exp, smul_eq_mul]
    have hprod : Real.exp (-k * t.1) * Real.exp (k * t.1) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc
      _ ≤ Real.exp (-k * t.1) * ∫ s in a..t.1, (K : ℝ) * ‖y - w‖ * Real.exp (k * s) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
      _ = (K : ℝ) / k * ‖y - w‖ *
          (1 - Real.exp (-k * t.1) * Real.exp (k * a)) := by
        rw [intervalIntegral.integral_const_mul, hexp, div_eq_mul_inv, ← hprod]
        ring
      _ ≤ (r : ℝ) * ‖y - w‖ := mul_le_of_le_one_right
        (mul_nonneg r.coe_nonneg (norm_nonneg _))
        (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  let y := hΦ.fixedPoint Φ
  refine ⟨weight y, (weight y).continuous.continuousOn, fun t ht => ?_⟩
  have heq := DFunLike.congr_fun hΦ.fixedPoint_isFixedPt.eq (⟨t, ht⟩ : Icc a b)
  change Real.exp (-k * t) • (z + ∫ s in a..t, F s (weight y s)) = y ⟨t, ht⟩ at heq
  change Real.exp (k * t) • y (projIcc a b hab t) = _
  rw [projIcc_of_mem hab ht, ← heq, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel,
    Real.exp_zero, one_smul]

private def adjointDrift (P : Params) (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (2 * x.1 + x.2 + P.ε - 1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) +
    (P.pr * x.2 - P.ε) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) +
    x.1 • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (P.pr * (2 * x.2 + x.1 - 1)) • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))

private def adjointDose (P : Params) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (((P.α + P.d) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (P.α • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod 0

private theorem adjointRate_eq (P : Params) (x p : ℝ × ℝ) (v : ℝ) :
    adjointRate P x v p = (adjointDrift P x + v • adjointDose P) p := by
  ext <;> simp [adjointRate, adjointDrift, adjointDose]

private theorem continuous_adjointDrift (P : Params) : Continuous (adjointDrift P) := by
  unfold adjointDrift
  fun_prop

private theorem intervalIntegrable_adjointRate {P : Params} {x p : ℝ → ℝ × ℝ} {u : ℝ → ℝ}
    {a b : ℝ} (hu : IsAdmissible P u) (hx : ContinuousOn x (uIcc a b))
    (hp : ContinuousOn p (uIcc a b)) :
    IntervalIntegrable (fun s => adjointRate P (x s) (u s) (p s)) volume a b := by
  simp only [adjointRate_eq, add_apply, smul_apply]
  have hd := (continuous_adjointDrift P).comp_continuousOn hx
  refine (hd.clm_apply hp).intervalIntegrable.add ?_
  exact (intervalIntegrable_dose hu a b).smul_continuousOn
    ((adjointDose P).continuous.comp_continuousOn hp)

private theorem uniform_lipschitz_adjointRate {P : Params} {x : ℝ → ℝ × ℝ} {u : ℝ → ℝ}
    {b : ℝ} (hu : IsAdmissible P u) (hx : ContinuousOn x (Icc 0 b)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 b, LipschitzWith K (adjointRate P (x t) (u t)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_adjointDrift P).comp_continuousOn hx)
  let K : ℝ≥0 := ⟨max C 0 + P.M * ‖adjointDose P‖,
    add_nonneg (le_max_right C 0) (mul_nonneg P.M_pos.le (norm_nonneg _))⟩
  refine ⟨K, fun t ht => ?_⟩
  let A := adjointDrift P (x t) + u t • adjointDose P
  have heq : adjointRate P (x t) (u t) = (A : (ℝ × ℝ) → ℝ × ℝ) :=
    funext fun p => adjointRate_eq P (x t) p (u t)
  rw [heq]
  refine A.lipschitzWith.weaken ?_
  apply NNReal.coe_le_coe.mp
  change ‖adjointDrift P (x t) + u t • adjointDose P‖ ≤ max C 0 + P.M * ‖adjointDose P‖
  refine (norm_add_le _ _).trans (add_le_add ((hC t ht).trans (le_max_left _ _)) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu.mem_Icc t).1]
  exact mul_le_mul_of_nonneg_right (hu.mem_Icc t).2 (norm_nonneg _)

private theorem exists_adjoint_with_terminal_value {P : Params} {x : ℝ → ℝ × ℝ}
    {u : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hu : IsAdmissible P u)
    (hx : ContinuousOn x (Icc 0 b)) (q : ℝ × ℝ) :
    ∃ p : ℝ → ℝ × ℝ, ContinuousOn p (Icc 0 b) ∧ p b = q ∧
      ∀ t ∈ Icc 0 b, p t = p 0 + ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p s) := by
  obtain ⟨K, hK⟩ := uniform_lipschitz_adjointRate hu hx
  have hrev {t : ℝ} (ht : t ∈ Icc 0 b) : b - t ∈ Icc 0 b :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  let F := fun t v => -adjointRate P (x (b - t)) (u (b - t)) v
  obtain ⟨y, hyc, hyeq⟩ := exists_integral_solution (F := F) hb q
    (fun t ht => (hK (b - t) (hrev ht)).neg) (fun w => by
      let g := fun s => adjointRate P (x s) (u s) (w (b - s))
      have hg : IntervalIntegrable g volume 0 b := intervalIntegrable_adjointRate hu
        (by rwa [uIcc_of_le hb]) (by have := w.continuous; fun_prop)
      have hsub := (hg.comp_sub_left b).neg
      change IntervalIntegrable (-(fun t => adjointRate P (x (b - t)) (u (b - t)) (w t)))
        volume 0 b
      simpa [g] using hsub.symm)
  let p := fun t => y (b - t)
  have hpc : ContinuousOn p (Icc 0 b) :=
    hyc.comp (by fun_prop) (fun t ht => hrev ht)
  refine ⟨p, hpc, ?_, fun t ht => ?_⟩
  · simpa [p] using hyeq 0 ⟨le_rfl, hb⟩
  let R := fun s => adjointRate P (x s) (u s) (p s)
  have hback {t : ℝ} (ht : t ∈ Icc 0 b) : p t = q - ∫ s in t..b, R s := by
    have hrefl : ∀ s : ℝ, F s (y s) = -R (b - s) := by
      intro s
      simp [F, R, p]
    change y (b - t) = _
    rw [hyeq (b - t) (hrev ht)]
    simp only [hrefl, intervalIntegral.integral_neg, ← sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_sub_left, sub_zero, sub_sub_cancel]
  have hI (c d : ℝ) (hc : c ∈ Icc 0 b) (hd : d ∈ Icc 0 b) : IntervalIntegrable R volume c d :=
    intervalIntegrable_adjointRate hu (hx.mono (uIcc_subset_Icc hc hd))
      (hpc.mono (uIcc_subset_Icc hc hd))
  change p t = p 0 + ∫ s in (0 : ℝ)..t, R s
  rw [hback ht, hback ⟨le_rfl, hb⟩, ← intervalIntegral.integral_add_adjacent_intervals
    (hI 0 t ⟨le_rfl, hb⟩ ht) (hI t b ht ⟨hb, le_rfl⟩)]
  abel

private theorem integral_arc_regularity {f R : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hR : IntervalIntegrable R volume 0 b)
    (hf : ∀ t ∈ Icc 0 b, f t = f 0 + ∫ s in (0 : ℝ)..t, R s) :
    AbsolutelyContinuousOnInterval f 0 b ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt f (R t) t := by
  constructor
  · apply ((contDiffOn_const (c := f 0)).absolutelyContinuousOnInterval.add
      (hR.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
    rw [uIcc_of_le hb]
    exact fun t ht => (hf t ht).symm
  · rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hR.ae_hasDerivAt_integral] with t ht ht'
    rw [uIcc_of_le hb] at ht
    apply ((ht (Ioo_subset_Icc_self ht') 0 ⟨le_rfl, hb⟩).const_add (f 0)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
    exact hf s (Ioo_subset_Icc_self hs)

private theorem projected_integral_arc_regularity {x R : ℝ → ℝ × ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hR : IntervalIntegrable R volume 0 b)
    (hx : ∀ t ∈ Icc 0 b, x t = x 0 + ∫ s in (0 : ℝ)..t, R s)
    (L : (ℝ × ℝ) →L[ℝ] ℝ) :
    AbsolutelyContinuousOnInterval (fun t => L (x t)) 0 b ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt (fun t => L (x t)) (L (R t)) t := by
  refine integral_arc_regularity hb ⟨L.integrable_comp hR.1, L.integrable_comp hR.2⟩
    (fun t ht => ?_)
  have ht' := uIcc_subset_Icc (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb⟩) ht
  rw [hx t ht, map_add, L.intervalIntegral_comp_comm (hR.mono_set (by
    rw [uIcc_of_le hb]
    exact ht'))]

private def stateRate (P : Params) (x : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  drift P x + u • doseField P x

private theorem intervalIntegrable_stateRate {P : Params} {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    {a b : ℝ} (hu : IsAdmissible P u) (hx : ContinuousOn x (uIcc a b)) :
    IntervalIntegrable (fun t => stateRate P (x t) (u t)) volume a b := by
  have h₁ : ContinuousOn (fun t => drift P (x t)) (uIcc a b) := by
    unfold drift
    fun_prop
  have h₂ : ContinuousOn (fun t => doseField P (x t)) (uIcc a b) := by
    unfold doseField
    fun_prop
  exact h₁.intervalIntegrable.add ((intervalIntegrable_dose hu a b).smul_continuousOn h₂)

private def statePairing (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

-- Pair the exact state increment with the reference adjoint. Only a quadratic drift
-- term remains after the linear terms cancel.
private theorem paired_endpoint_increment {P : Params} {u v : ℝ → ℝ}
    {x y p : ℝ → ℝ × ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hu : IsAdmissible P u) (hv : IsAdmissible P v) (hx : ContinuousOn x (Icc 0 b))
    (hy : ContinuousOn y (Icc 0 b)) (hp : ContinuousOn p (Icc 0 b))
    (hxEq : ∀ t ∈ Icc 0 b, x t = x 0 + ∫ s in (0 : ℝ)..t, stateRate P (x s) (u s))
    (hyEq : ∀ t ∈ Icc 0 b, y t = y 0 + ∫ s in (0 : ℝ)..t, stateRate P (y s) (v s))
    (hpEq : ∀ t ∈ Icc 0 b, p t = p 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p s)) :
    statePairing (p b) (y b - x b) - statePairing (p 0) (y 0 - x 0) =
      ∫ t in (0 : ℝ)..b, ((v t - u t) * switchingFunction P (p t) (y t) -
        tumourVolume (y t - x t) *
          ((p t).1 * (y t - x t).1 + P.pr * (p t).2 * (y t - x t).2)) := by
  have Ix := intervalIntegrable_stateRate (x := x) hu (by rwa [uIcc_of_le hb])
  have Iy := intervalIntegrable_stateRate (x := y) hv (by rwa [uIcc_of_le hb])
  have Ip := intervalIntegrable_adjointRate (x := x) (p := p) hu
    (by rwa [uIcc_of_le hb]) (by rwa [uIcc_of_le hb])
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  obtain ⟨ACx₁, dx₁⟩ := projected_integral_arc_regularity hb Ix hxEq L₁
  obtain ⟨ACx₂, dx₂⟩ := projected_integral_arc_regularity hb Ix hxEq L₂
  obtain ⟨ACy₁, dy₁⟩ := projected_integral_arc_regularity hb Iy hyEq L₁
  obtain ⟨ACy₂, dy₂⟩ := projected_integral_arc_regularity hb Iy hyEq L₂
  obtain ⟨ACp₁, dp₁⟩ := projected_integral_arc_regularity hb Ip hpEq L₁
  obtain ⟨ACp₂, dp₂⟩ := projected_integral_arc_regularity hb Ip hpEq L₂
  let F := fun t => statePairing (p t) (y t - x t)
  have hF : AbsolutelyContinuousOnInterval F 0 b :=
    (ACp₁.fun_mul (ACy₁.fun_sub ACx₁)).fun_add (ACp₂.fun_mul (ACy₂.fun_sub ACx₂))
  rw [← hF.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hb, ← ae_restrict_iff' measurableSet_Ioc, restrict_Ioc_eq_restrict_Icc]
  filter_upwards [dx₁, dx₂, dy₁, dy₂, dp₁, dp₂] with t dx₁ dx₂ dy₁ dy₂ dp₁ dp₂
  have dF := (dp₁.mul (dy₁.sub dx₁)).add (dp₂.mul (dy₂.sub dx₂))
  rw [show deriv F t = _ from dF.deriv]
  dsimp [stateRate, statePairing, adjointRate, drift, doseField, switchingFunction, tumourVolume,
    L₁, L₂]
  ring

private theorem min_hamiltonian_le (P : Params) (p x : ℝ × ℝ) {v : ℝ} (hv : v ∈ Icc 0 P.M) :
    min (hamiltonian P 0 p x 0) (hamiltonian P 0 p x P.M) ≤ hamiltonian P 0 p x v := by
  rcases le_or_gt 0 (switchingFunction P p x) with hΦ | hΦ
  · refine (min_le_left _ _).trans ?_
    simp only [hamiltonian, zero_mul, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hv.1 hΦ)
  · refine (min_le_right _ _).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonpos_right hv.2 hΦ.le) _

private theorem hamiltonian_at_fixed_dose_derivative {P : Params} {u t : ℝ}
    {x p : ℝ → ℝ × ℝ}
    (dx₁ : HasDerivAt (fun s => (x s).1)
      ((drift P (x t)).1 + u * (doseField P (x t)).1) t)
    (dx₂ : HasDerivAt (fun s => (x s).2)
      ((drift P (x t)).2 + u * (doseField P (x t)).2) t)
    (dp₁ : HasDerivAt (fun s => (p s).1) (adjointRate P (x t) u (p t)).1 t)
    (dp₂ : HasDerivAt (fun s => (p s).2) (adjointRate P (x t) u (p t)).2 t) :
    HasDerivAt (fun s => hamiltonian P 0 (p s) (x s) u) 0 t := by
  have dN := (hasDerivAt_const t (1 : ℝ)).sub (dx₁.add dx₂)
  have df₁ := (dN.mul dx₁).sub (dx₁.const_mul P.ε)
  have df₂ := ((dN.const_mul P.pr).mul dx₂).add (dx₁.const_mul P.ε)
  have dg₁ := dx₁.const_mul (-(P.α + P.d))
  have dg₂ := dx₁.const_mul P.α
  have dΦ := (dp₁.mul dg₁).add (dp₂.mul dg₂)
  have dH := (((dp₁.mul df₁).add (dp₂.mul df₂)).const_add (-(0 : ℝ))).add (dΦ.const_mul u)
  convert dH using 1
  · funext s
    rfl
  · dsimp [adjointRate, drift, doseField]
    ring

-- For an autonomous system the minimized Hamiltonian is constant along an extremal.
private theorem const_min_hamiltonian {P : Params} {u : ℝ → ℝ} {x p : ℝ → ℝ × ℝ}
    {b : ℝ} (hb : 0 ≤ b) (hu : IsAdmissible P u) (hx : IsTrajectory P u x)
    (hp : ContinuousOn p (Icc 0 b))
    (hpEq : ∀ t ∈ Icc 0 b, p t = p 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p s))
    (hmin : ∀ᵐ t ∂volume.restrict (Icc 0 b),
      ∀ v ∈ Icc 0 P.M, hamiltonian P 0 (p t) (x t) (u t) ≤ hamiltonian P 0 (p t) (x t) v) :
    ∃ c, ∀ t ∈ Icc 0 b, min (hamiltonian P 0 (p t) (x t) 0)
      (hamiltonian P 0 (p t) (x t) P.M) = c := by
  have hcx : ContinuousOn x (uIcc 0 b) := hx.continuousOn.mono (by
    rw [uIcc_of_le hb]
    exact Icc_subset_Ici_self)
  have hri₁ := intervalIntegrable_componentRate (f := fun q => (drift P q).1)
    (g := fun q => (doseField P q).1) (by unfold drift; fun_prop) (by unfold doseField; fun_prop)
    hu hcx
  have hri₂ := intervalIntegrable_componentRate (f := fun q => (drift P q).2)
    (g := fun q => (doseField P q).2) (by unfold drift; fun_prop) (by unfold doseField; fun_prop)
    hu hcx
  obtain ⟨hx₁, dx₁⟩ := integral_arc_regularity hb hri₁ (fun t ht => hx.fst_eq t ht.1)
  obtain ⟨hx₂, dx₂⟩ := integral_arc_regularity hb hri₂ (fun t ht => hx.snd_eq t ht.1)
  have Ip := intervalIntegrable_adjointRate hu hcx (by rwa [uIcc_of_le hb])
  obtain ⟨hp₁, dp₁⟩ := projected_integral_arc_regularity hb Ip hpEq
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  obtain ⟨hp₂, dp₂⟩ := projected_integral_arc_regularity hb Ip hpEq
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let H (v : ℝ) (t : ℝ) := hamiltonian P 0 (p t) (x t) v
  have hH (v : ℝ) : AbsolutelyContinuousOnInterval (H v) 0 b := by
    have oneAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) 0 b :=
      contDiffOn_const.absolutelyContinuousOnInterval
    have zeroAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => -(0 : ℝ)) 0 b :=
      contDiffOn_const.absolutelyContinuousOnInterval
    have hN := oneAC.fun_sub (hx₁.fun_add hx₂)
    have hF₁ := (hN.fun_mul hx₁).fun_sub (hx₁.const_mul P.ε)
    have hF₂ := ((hN.const_mul P.pr).fun_mul hx₂).fun_add (hx₁.const_mul P.ε)
    have hG₁ := hx₁.const_mul (-(P.α + P.d))
    have hG₂ := hx₁.const_mul P.α
    exact (zeroAC.fun_add ((hp₁.fun_mul hF₁).fun_add (hp₂.fun_mul hF₂))).fun_add <|
      ((hp₁.fun_mul hG₁).fun_add (hp₂.fun_mul hG₂)).const_mul v
  let Hmin := fun t => min (H 0 t) (H P.M t)
  have hHmin : AbsolutelyContinuousOnInterval Hmin 0 b := by
    refine ((hH 0).fun_add
      ((LipschitzWith.id.const_min (0 : ℝ)).comp_absolutelyContinuousOnInterval
        ((hH P.M).fun_sub (hH 0)))).congr ?_
    intro t _
    simp only [Function.comp_apply, Hmin, id_eq, add_min, add_zero]
    congr 1
    ring
  have hder : ∀ᵐ t, t ∈ uIcc 0 b → HasDerivAt Hmin 0 t := by
    rw [uIcc_of_le hb, ← ae_restrict_iff' measurableSet_Icc]
    have hm := hHmin.ae_differentiableAt
    rw [uIcc_of_le hb, ← ae_restrict_iff' measurableSet_Icc] at hm
    filter_upwards [dx₁, dx₂, dp₁, dp₂, hm, hmin] with t dx₁ dx₂ dp₁ dp₂ hm hmin
    have hmatch : H (u t) t = Hmin t :=
      le_antisymm (le_min (hmin 0 ⟨le_rfl, P.M_pos.le⟩) (hmin P.M ⟨P.M_pos.le, le_rfl⟩))
        (min_hamiltonian_le P (p t) (x t) (hu.mem_Icc t))
    have hloc : IsLocalMin (H (u t) - Hmin) t := by
      apply Filter.Eventually.of_forall
      intro s
      simp only [Pi.sub_apply, hmatch, sub_self]
      exact sub_nonneg.mpr (min_hamiltonian_le P (p s) (x s) (hu.mem_Icc t))
    have hD : HasDerivAt (H (u t)) 0 t :=
      hamiltonian_at_fixed_dose_derivative dx₁ dx₂ dp₁ dp₂
    have hz := hloc.hasDerivAt_eq_zero (hD.sub hm.hasDerivAt)
    exact hm.hasDerivAt.congr_deriv (by linarith)
  simpa only [uIcc_of_le hb] using hHmin.const_of_ae_hasDerivAt_zero hder

private theorem adjoint_ne_zero_of_terminal_ne_zero {P : Params} {u : ℝ → ℝ}
    {x p : ℝ → ℝ × ℝ} {b : ℝ} (hb : 0 ≤ b) (hu : IsAdmissible P u)
    (hx : ContinuousOn x (Icc 0 b)) (hp : ContinuousOn p (Icc 0 b))
    (hpEq : ∀ t ∈ Icc 0 b, p t = p 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p s))
    (hpne : p b ≠ 0) : ∀ t ∈ Icc 0 b, p t ≠ 0 := by
  intro t ht htzero
  obtain ⟨K, hK⟩ := uniform_lipschitz_adjointRate hu hx
  let R := fun s => adjointRate P (x s) (u s) (p s)
  have hI {r : ℝ} (hr : r ∈ Icc 0 b) : IntervalIntegrable R volume 0 r := by
    have hsub := uIcc_subset_Icc (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb⟩) hr
    exact intervalIntegrable_adjointRate hu (hx.mono hsub) (hp.mono hsub)
  have hshift {s : ℝ} (hs : s ∈ Icc 0 (b - t)) : s + t ∈ Icc 0 b :=
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩
  have hnorm : ContinuousOn (fun s => ‖p (s + t)‖) (Icc 0 (b - t)) :=
    (hp.comp (by fun_prop) fun _ hs => hshift hs).norm
  have hg (s : ℝ) (hs : s ∈ Icc 0 (b - t)) :
      ‖p (s + t)‖ ≤ 0 + (K : ℝ) * ∫ r in (0 : ℝ)..s, ‖p (r + t)‖ := by
    have heq : p (s + t) = ∫ r in (0 : ℝ)..s, R (r + t) := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, ←
        intervalIntegral.integral_interval_sub_left (hI (hshift hs)) (hI ht)]
      have h := congrArg (fun w => p (s + t) - w) htzero
      rw [sub_zero] at h
      rw [← h, hpEq (s + t) (hshift hs), hpEq t ht, add_sub_add_left_eq_sub]
    simp only [zero_add]
    rw [heq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r hr => ?_)
      ((hnorm.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
        |>.const_mul _)
    have hv : r + t ∈ Icc 0 b := hshift ⟨hr.1.le, hr.2.trans hs.2⟩
    have h := (hK (r + t) hv).dist_le_mul (p (r + t)) 0
    simpa [R, adjointRate_eq] using h
  have he := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral K.coe_nonneg
    hnorm.integrableOn_Icc (fun _ _ => norm_nonneg _) hg (b - t) ⟨sub_nonneg.mpr ht.2, le_rfl⟩
  apply hpne
  exact norm_le_zero_iff.mp (by simpa only [sub_add_cancel, zero_mul] using he)

private theorem minimizes_of_integral_variations {P : Params} {u : ℝ → ℝ}
    {x p : ℝ → ℝ × ℝ} {b : ℝ} (hb : 0 ≤ b) (hu : IsAdmissible P u)
    (hx : ContinuousOn x (Icc 0 b)) (hp : ContinuousOn p (Icc 0 b))
    (hvar : ∀ v : ℝ → ℝ, IsAdmissible P v →
      0 ≤ ∫ t in (0 : ℝ)..b, (v t - u t) * switchingFunction P (p t) (x t)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 b),
      ∀ v ∈ Icc 0 P.M, hamiltonian P 0 (p t) (x t) (u t) ≤ hamiltonian P 0 (p t) (x t) v := by
  classical
  let Φ := fun t => switchingFunction P (p t) (x t)
  have hΦ : ContinuousOn Φ (uIcc 0 b) := by
    rw [uIcc_of_le hb]
    unfold Φ switchingFunction doseField
    fun_prop
  have htest (c : ℝ) (hc : c ∈ Icc 0 P.M) :
      ∀ᵐ t ∂volume.restrict (Icc 0 b), 0 ≤ (c - u t) * Φ t := by
    have hI := ((intervalIntegrable_const (c := c)).sub
      (intervalIntegrable_dose hu 0 b)).mul_continuousOn hΦ
    rw [← restrict_Ioc_eq_restrict_Icc]
    refine ae_nonneg_of_forall_setIntegral_nonneg hI.1 fun s hs _ => ?_
    let v := s.piecewise (fun _ => c) u
    have hv : IsAdmissible P v := by
      refine ⟨measurable_const.piecewise hs hu.measurable, fun t => ?_⟩
      by_cases ht : t ∈ s
      · simpa [v, ht] using hc
      · simpa [v, ht] using hu.mem_Icc t
    have heq : (fun t => (v t - u t) * Φ t) = s.indicator (fun t => (c - u t) * Φ t) := by
      ext t
      by_cases ht : t ∈ s <;> simp [v, ht]
    have hpos : 0 ≤ ∫ t in (0 : ℝ)..b, (v t - u t) * Φ t := hvar v hv
    rw [heq, intervalIntegral.integral_of_le hb, integral_indicator hs] at hpos
    exact hpos
  filter_upwards [htest 0 ⟨le_rfl, P.M_pos.le⟩, htest P.M ⟨P.M_pos.le, le_rfl⟩] with t h₀ hM
  intro v hv
  have h (c : ℝ) (hc : 0 ≤ (c - u t) * Φ t) :
      hamiltonian P 0 (p t) (x t) (u t) ≤ hamiltonian P 0 (p t) (x t) c := by
    unfold hamiltonian
    apply add_le_add_right
    rw [sub_mul] at hc
    exact sub_nonneg.mp hc
  exact (le_min (h 0 h₀) (h P.M hM)).trans (min_hamiltonian_le P (p t) (x t) hv)

private theorem exists_lift_of_terminal_adjoint_certificate {P : Params} {u : ℝ → ℝ}
    {x p : ℝ → ℝ × ℝ} {b : ℝ} (hb : 0 ≤ b) (hu : IsAdmissible P u) (hx : IsTrajectory P u x)
    (hp : ContinuousOn p (Icc 0 b)) (hpne : p b ≠ 0)
    (hpEq : ∀ t ∈ Icc 0 b, p t = p 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p s))
    (hvar : ∀ v : ℝ → ℝ, IsAdmissible P v →
      0 ≤ ∫ t in (0 : ℝ)..b, (v t - u t) * switchingFunction P (p t) (x t))
    (hbpos : 0 < b)
    (henergy : 0 ≤ ∫ t in (0 : ℝ)..b, hamiltonian P 0 (p t) (x t) (u t)) :
    ∃ p₀, IsExtremalLift P u x b p₀ p := by
  have hxc : ContinuousOn x (Icc 0 b) := hx.continuousOn.mono Icc_subset_Ici_self
  have hm := minimizes_of_integral_variations hb hu hxc hp hvar
  obtain ⟨c, hc⟩ := const_min_hamiltonian hb hu hx hp hpEq hm
  have hHc : ∀ᵐ t ∂volume.restrict (Icc 0 b), hamiltonian P 0 (p t) (x t) (u t) = c := by
    filter_upwards [hm, ae_restrict_mem measurableSet_Icc] with t ht ht'
    rw [← hc t ht']
    exact le_antisymm (le_min (ht 0 ⟨le_rfl, P.M_pos.le⟩) (ht P.M ⟨P.M_pos.le, le_rfl⟩))
      (min_hamiltonian_le P (p t) (x t) (hu.mem_Icc t))
  have hint : (∫ t in (0 : ℝ)..b, hamiltonian P 0 (p t) (x t) (u t)) =
      ∫ _ in (0 : ℝ)..b, c := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hb]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hHc] with t ht ht'
    exact ht (Ioc_subset_Icc_self ht')
  rw [hint, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at henergy
  have hc₀ : 0 ≤ c := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg hbpos (lt_of_not_ge hneg)
    linarith
  have hR {t : ℝ} (ht : t ∈ Icc 0 b) :
      IntervalIntegrable (fun s => adjointRate P (x s) (u s) (p s)) volume 0 t :=
    intervalIntegrable_adjointRate hu (hxc.mono (uIcc_subset_Icc ⟨le_rfl, hb⟩ ht))
      (hp.mono (uIcc_subset_Icc ⟨le_rfl, hb⟩ ht))
  have hshift (t v : ℝ) :
      hamiltonian P c (p t) (x t) v = hamiltonian P 0 (p t) (x t) v - c := by
    unfold hamiltonian
    ring
  refine ⟨c, ⟨hc₀, hp, ?_, ?_, fun t ht => Or.inr
    (adjoint_ne_zero_of_terminal_ne_zero hb hu hxc hp hpEq hpne t ht), ?_, ?_⟩⟩
  · intro t ht
    have h := congrArg (ContinuousLinearMap.fst ℝ ℝ ℝ) (hpEq t ht)
    rwa [map_add, ← (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm (hR ht)] at h
  · intro t ht
    have h := congrArg (ContinuousLinearMap.snd ℝ ℝ ℝ) (hpEq t ht)
    rwa [map_add, ← (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm (hR ht)] at h
  · filter_upwards [hm] with t ht v hv
    simpa only [hshift] using sub_le_sub_right (ht v hv) c
  · filter_upwards [hm, ae_restrict_mem measurableSet_Icc] with t ht ht'
    rw [hshift, ← hc t ht']
    exact sub_eq_zero.mpr (le_antisymm (le_min (ht 0 ⟨le_rfl, P.M_pos.le⟩)
      (ht P.M ⟨P.M_pos.le, le_rfl⟩)) (min_hamiltonian_le P (p t) (x t) (hu.mem_Icc t)))

private theorem separates_endpoint_cone {C : Set (ℝ × ℝ)} {d : ℝ × ℝ}
    (hC : Convex ℝ C) (h₀ : (0 : ℝ × ℝ) ∈ C)
    (hsmul : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ C, r • x ∈ C)
    (hd : d ∉ interior C) :
    ∃ q : ℝ × ℝ, q ≠ 0 ∧ (∀ x ∈ C, 0 ≤ statePairing q x) ∧ statePairing q d ≤ 0 := by
  have hsep :
      ∃ L : (ℝ × ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧ (∀ x ∈ C, 0 ≤ L x) ∧ L d ≤ 0 := by
    by_cases hi : (interior C).Nonempty
    · obtain ⟨f, hf, hfd⟩ := geometric_hahn_banach_of_nonempty_interior_point hC hd hi
      have hf₀ := hfd 0 h₀
      rw [map_zero] at hf₀
      refine ⟨-f.toLinearMap,
        neg_ne_zero.mpr (fun h => hf
          (ContinuousLinearMap.ext fun z => DFunLike.congr_fun h z)),
        fun x hx => neg_nonneg.mpr ?_, neg_nonpos.mpr hf₀⟩
      by_contra! hfx
      let r := (f d + 1) / f x
      have hr : 0 ≤ r := div_nonneg (by linarith) hfx.le
      have h := hfd (r • x) (hsmul r hr x hx)
      rw [map_smul, smul_eq_mul] at h
      dsimp [r] at h
      have hfx' : f x ≠ 0 := ne_of_gt hfx
      rw [div_mul_cancel₀ _ hfx'] at h
      linarith
    · have hproper : Submodule.span ℝ C < ⊤ := by
        refine lt_top_iff_ne_top.mpr fun hs =>
          hi (hC.interior_nonempty_iff_affineSpan_eq_top.mpr ?_)
        rw [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ C h₀), hs,
          Submodule.toAffineSubspace_top]
      obtain ⟨L, hL, hker⟩ := (Submodule.span ℝ C).exists_le_ker_of_lt_top hproper
      have hz (x : ℝ × ℝ) (hx : x ∈ C) : L x = 0 := hker (Submodule.subset_span hx)
      rcases le_or_gt (L d) 0 with h | h
      · exact ⟨L, hL, fun x hx => (hz x hx).ge, h⟩
      · exact ⟨-L, neg_ne_zero.mpr hL, fun x hx => neg_nonneg.mpr (hz x hx).le,
          neg_nonpos.mpr h.le⟩
  obtain ⟨L, hL, hLC, hLd⟩ := hsep
  let q : ℝ × ℝ := (L (1, 0), L (0, 1))
  have hpair (x : ℝ × ℝ) : statePairing q x = L x := by
    have hr : x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) = x := by
      ext <;> simp
    conv_rhs => rw [← hr, map_add, map_smul, map_smul]
    simp [q, statePairing, mul_comm]
  refine ⟨q, fun hq => hL ?_, fun x hx => hpair x ▸ hLC x hx, hpair d ▸ hLd⟩
  apply LinearMap.ext
  intro x
  rw [← hpair x, hq]
  simp [statePairing]

/-! ### A truncated, time-rescaled state equation -/

private def clampBox (r : ℝ) : ℝ := max (-1) (min 2 r)

private def boxProj (y : ℝ × ℝ) : ℝ × ℝ := (clampBox y.1, clampBox y.2)

private def boxSet : Set (ℝ × ℝ) := Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2

private theorem clampBox_mem (r : ℝ) : clampBox r ∈ Icc (-1 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem boxProj_mem (y : ℝ × ℝ) : boxProj y ∈ boxSet :=
  ⟨clampBox_mem _, clampBox_mem _⟩

private theorem clampBox_of_mem {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 2) : clampBox r = r := by
  rw [clampBox, min_eq_right hr.2, max_eq_right hr.1]

private theorem boxProj_of_mem {y : ℝ × ℝ} (hy : y ∈ boxSet) : boxProj y = y := by
  rw [boxProj, clampBox_of_mem hy.1, clampBox_of_mem hy.2]

private theorem abs_clampBox_sub_le (r s : ℝ) : |clampBox r - clampBox s| ≤ |r - s| := by
  have h := ((LipschitzWith.id.const_min 2).const_max (-1)).dist_le_mul r s
  simpa [clampBox, Real.dist_eq] using h

private theorem norm_boxProj_sub_le (y y' : ℝ × ℝ) : ‖boxProj y - boxProj y'‖ ≤ ‖y - y'‖ := by
  have h₁ : |y.1 - y'.1| ≤ ‖y - y'‖ := by simpa using norm_fst_le (y - y')
  have h₂ : |y.2 - y'.2| ≤ ‖y - y'‖ := by simpa using norm_snd_le (y - y')
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · simpa [boxProj] using (abs_clampBox_sub_le _ _).trans h₁
  · simpa [boxProj] using (abs_clampBox_sub_le _ _).trans h₂

private theorem continuous_boxProj : Continuous boxProj := by
  unfold boxProj clampBox
  fun_prop

private theorem doseField_sub (P : Params) (y y' : ℝ × ℝ) :
    doseField P y - doseField P y' = doseField P (y - y') := by
  ext <;> simp [doseField] <;> ring

private theorem norm_doseField_le (P : Params) (w : ℝ × ℝ) :
    ‖doseField P w‖ ≤ (P.α + P.d) * ‖w‖ := by
  have hw : |w.1| ≤ ‖w‖ := by simpa using norm_fst_le w
  have hα := P.α_nonneg
  have hd := P.d_pos
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · simp only [doseField, Real.norm_eq_abs, abs_mul, abs_neg]
    rw [abs_of_nonneg (by linarith : 0 ≤ P.α + P.d)]
    exact mul_le_mul_of_nonneg_left hw (by linarith)
  · simp only [doseField, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg hα]
    nlinarith [abs_nonneg w.1, norm_nonneg w]

private theorem drift_box_constants (P : Params) :
    ∃ Kf Bf : ℝ, 0 ≤ Kf ∧ 0 ≤ Bf ∧
      (∀ y ∈ boxSet, ∀ y' ∈ boxSet, ‖drift P y - drift P y'‖ ≤ Kf * ‖y - y'‖) ∧
      ∀ y ∈ boxSet, ‖drift P y‖ ≤ Bf := by
  have hconv : Convex ℝ boxSet := (convex_Icc _ _).prod (convex_Icc _ _)
  have hcpt : IsCompact boxSet := isCompact_Icc.prod isCompact_Icc
  have hcd : ContDiff ℝ 1 (drift P) := by
    unfold drift
    fun_prop
  obtain ⟨K, hK⟩ := hcd.contDiffOn.exists_lipschitzOnWith one_ne_zero hconv hcpt
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hcd.continuous.continuousOn
  refine ⟨K, max B 0, K.coe_nonneg, le_max_right _ _, fun y hy y' hy' => ?_,
    fun y hy => (hB y hy).trans (le_max_left _ _)⟩
  have h := hK.dist_le_mul y hy y' hy'
  rwa [dist_eq_norm, dist_eq_norm] at h

private def sRate (P : Params) (l m : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  l • drift P (boxProj y) + m • doseField P (boxProj y)

private theorem norm_sRate_sub_le {P : Params} {Kf Bf : ℝ}
    (hL : ∀ y ∈ boxSet, ∀ y' ∈ boxSet, ‖drift P y - drift P y'‖ ≤ Kf * ‖y - y'‖)
    (hB : ∀ y ∈ boxSet, ‖drift P y‖ ≤ Bf) (hKf : 0 ≤ Kf) (l l' m m' : ℝ) (y y' : ℝ × ℝ) :
    ‖sRate P l m y - sRate P l' m' y'‖ ≤
      (|l'| * Kf + |m'| * (P.α + P.d)) * ‖y - y'‖ +
        (|l - l'| * Bf + |m - m'| * (2 * (P.α + P.d))) := by
  have key : sRate P l m y - sRate P l' m' y' =
      (l - l') • drift P (boxProj y) + (m - m') • doseField P (boxProj y) +
        l' • (drift P (boxProj y) - drift P (boxProj y')) +
          m' • doseField P (boxProj y - boxProj y') := by
    rw [← doseField_sub]
    simp only [sRate]
    module
  have hπ := norm_boxProj_sub_le y y'
  have hαd : 0 ≤ P.α + P.d := by linarith [P.α_nonneg, P.d_pos]
  have hπ2 : ‖boxProj y‖ ≤ 2 := by
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩ <;> simp only [boxProj, Real.norm_eq_abs] <;>
      exact abs_le.mpr ⟨by linarith [(clampBox_mem y.1).1, (clampBox_mem y.2).1],
        by linarith [(clampBox_mem y.1).2, (clampBox_mem y.2).2]⟩
  have h₁ : ‖(l - l') • drift P (boxProj y)‖ ≤ |l - l'| * Bf := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _ (boxProj_mem y)) (abs_nonneg _)
  have h₂ : ‖(m - m') • doseField P (boxProj y)‖ ≤ |m - m'| * (2 * (P.α + P.d)) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_doseField_le P _).trans ?_) (abs_nonneg _)
    nlinarith
  have h₃ : ‖l' • (drift P (boxProj y) - drift P (boxProj y'))‖ ≤ |l'| * (Kf * ‖y - y'‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (hL _ (boxProj_mem y) _ (boxProj_mem y')).trans (mul_le_mul_of_nonneg_left hπ hKf)
  have h₄ : ‖m' • doseField P (boxProj y - boxProj y')‖ ≤ |m'| * ((P.α + P.d) * ‖y - y'‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (norm_doseField_le P _).trans (mul_le_mul_of_nonneg_left hπ hαd)
  rw [key]
  refine norm_add₄_le.trans ?_
  linarith

private theorem intervalIntegrable_of_abs_le {m : ℝ → ℝ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ s, |m s| ≤ B) (a b : ℝ) : IntervalIntegrable m volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := B) measure_Ioc_lt_top.ne
    hm.aestronglyMeasurable (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hB t)

private theorem intervalIntegrable_sRate {P : Params} {l : ℝ} {m : ℝ → ℝ} (hm : Measurable m)
    {B : ℝ} (hB : ∀ s, |m s| ≤ B) {y : ℝ → ℝ × ℝ} {a b : ℝ} (hy : ContinuousOn y (uIcc a b)) :
    IntervalIntegrable (fun s => sRate P l (m s) (y s)) volume a b := by
  have hπ : ContinuousOn (fun s => boxProj (y s)) (uIcc a b) :=
    continuous_boxProj.comp_continuousOn hy
  have h₁ : ContinuousOn (fun s => l • drift P (boxProj (y s))) (uIcc a b) := by
    have hd : Continuous (drift P) := by unfold drift; fun_prop
    exact (hd.comp_continuousOn hπ).const_smul l
  have h₂ : ContinuousOn (fun s => doseField P (boxProj (y s))) (uIcc a b) := by
    have hd : Continuous (doseField P) := by unfold doseField; fun_prop
    exact hd.comp_continuousOn hπ
  exact h₁.intervalIntegrable.add ((intervalIntegrable_of_abs_le hm hB a b).smul_continuousOn h₂)

private theorem exists_sRate_solution {P : Params} {Kf Bf : ℝ} (hKf : 0 ≤ Kf)
    (hL : ∀ y ∈ boxSet, ∀ y' ∈ boxSet, ‖drift P y - drift P y'‖ ≤ Kf * ‖y - y'‖)
    (hBf : ∀ y ∈ boxSet, ‖drift P y‖ ≤ Bf) {b : ℝ} (hb : 0 ≤ b) (z : ℝ × ℝ) (l : ℝ)
    {m : ℝ → ℝ} (hm : Measurable m) {B : ℝ} (hB : ∀ s, |m s| ≤ B) :
    ∃ y : ℝ → ℝ × ℝ, ContinuousOn y (Icc 0 b) ∧
      ∀ t ∈ Icc 0 b, y t = z + ∫ s in (0 : ℝ)..t, sRate P l (m s) (y s) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hαd : 0 ≤ P.α + P.d := by linarith [P.α_nonneg, P.d_pos]
  let K : ℝ≥0 := ⟨|l| * Kf + B * (P.α + P.d),
    add_nonneg (mul_nonneg (abs_nonneg _) hKf) (mul_nonneg hB0 hαd)⟩
  refine exists_integral_solution (F := fun s y => sRate P l (m s) y) hb z (K := K)
    (fun t _ => LipschitzWith.of_dist_le_mul fun y y' => ?_) (fun w => ?_)
  · rw [dist_eq_norm, dist_eq_norm]
    have h := norm_sRate_sub_le hL hBf hKf l l (m t) (m t) y y'
    simp only [sub_self, abs_zero, zero_mul, add_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    change _ ≤ |l| * Kf + B * (P.α + P.d)
    nlinarith [hB t]
  · exact intervalIntegrable_sRate hm hB w.continuous.continuousOn

private theorem norm_sub_le_of_rates {y y' R R' : ℝ → ℝ × ℝ} {b K D : ℝ} (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hy : ContinuousOn y (Icc 0 b)) (hy' : ContinuousOn y' (Icc 0 b))
    (hR : IntervalIntegrable R volume 0 b) (hR' : IntervalIntegrable R' volume 0 b)
    (hyEq : ∀ t ∈ Icc 0 b, y t = y 0 + ∫ s in (0 : ℝ)..t, R s)
    (hy'Eq : ∀ t ∈ Icc 0 b, y' t = y' 0 + ∫ s in (0 : ℝ)..t, R' s) (h0 : y 0 = y' 0)
    (hbound : ∀ s ∈ Icc 0 b, ‖R s - R' s‖ ≤ K * ‖y s - y' s‖ + D) :
    ∀ t ∈ Icc 0 b, ‖y t - y' t‖ ≤ D * b * Real.exp (K * b) := by
  have hc : ContinuousOn (fun s => ‖y s - y' s‖) (Icc 0 b) := (hy.sub hy').norm
  have hg := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (a := D * b) hK
    hc.integrableOn_Icc (fun _ _ => norm_nonneg _) ?_
  · intro t ht
    exact (hg t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) (mul_nonneg hD hb))
  intro t ht
  have hsub : uIcc 0 t ⊆ Icc 0 b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hsub' : uIcc 0 t ⊆ uIcc 0 b := by
    rw [uIcc_of_le hb]
    exact hsub
  have hRt : IntervalIntegrable R volume 0 t := hR.mono_set hsub'
  have hR't : IntervalIntegrable R' volume 0 t := hR'.mono_set hsub'
  have heq : y t - y' t = ∫ s in (0 : ℝ)..t, (R s - R' s) := by
    rw [intervalIntegral.integral_sub hRt hR't, hyEq t ht, hy'Eq t ht, h0]
    abel
  have hct : ContinuousOn (fun s => ‖y s - y' s‖) (uIcc 0 t) := hc.mono hsub
  have hcont : ContinuousOn (fun s => K * ‖y s - y' s‖ + D) (uIcc 0 t) :=
    (hct.const_smul K).add continuousOn_const
  rw [heq]
  calc ‖∫ s in (0 : ℝ)..t, (R s - R' s)‖ ≤ ∫ s in (0 : ℝ)..t, (K * ‖y s - y' s‖ + D) :=
        intervalIntegral.norm_integral_le_of_norm_le ht.1
          (ae_of_all _ fun s hs => hbound s ⟨hs.1.le, hs.2.trans ht.2⟩) hcont.intervalIntegrable
    _ = K * (∫ s in (0 : ℝ)..t, ‖y s - y' s‖) + D * t := by
        rw [intervalIntegral.integral_add (hct.intervalIntegrable.const_mul K)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        ring
    _ ≤ D * b + K * ∫ s in (0 : ℝ)..t, ‖y s - y' s‖ := by
        nlinarith [mul_le_mul_of_nonneg_left ht.2 hD]

/-! ### First-order error of the endpoint map, paired with an adjoint -/

private theorem intervalIntegrable_statePairing {p w : ℝ → ℝ × ℝ} {a b : ℝ}
    (hp : ContinuousOn p (uIcc a b)) (hw : IntervalIntegrable w volume a b) :
    IntervalIntegrable (fun s => statePairing (p s) (w s)) volume a b := by
  have h₁ : IntervalIntegrable (fun s => (w s).1) volume a b :=
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hw.1,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hw.2⟩
  have h₂ : IntervalIntegrable (fun s => (w s).2) volume a b :=
    ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hw.1,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hw.2⟩
  exact (h₁.continuousOn_mul hp.fst).add (h₂.continuousOn_mul hp.snd)

private theorem statePairing_comm (p q : ℝ × ℝ) : statePairing p q = statePairing q p := by
  unfold statePairing
  ring

private theorem paired_increment {P : Params} {u : ℝ → ℝ} {x y y' p Ry Ry' : ℝ → ℝ × ℝ}
    {b : ℝ} (hb : 0 ≤ b) (hu : IsAdmissible P u) (hx : ContinuousOn x (Icc 0 b))
    (hp : ContinuousOn p (Icc 0 b))
    (hRy : IntervalIntegrable Ry volume 0 b) (hRy' : IntervalIntegrable Ry' volume 0 b)
    (hyEq : ∀ t ∈ Icc 0 b, y t = y 0 + ∫ s in (0 : ℝ)..t, Ry s)
    (hy'Eq : ∀ t ∈ Icc 0 b, y' t = y' 0 + ∫ s in (0 : ℝ)..t, Ry' s)
    (hpEq : ∀ t ∈ Icc 0 b, p t = p 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p s)) :
    statePairing (p b) (y b - y' b) - statePairing (p 0) (y 0 - y' 0) =
      ∫ t in (0 : ℝ)..b, (statePairing (adjointRate P (x t) (u t) (p t)) (y t - y' t) +
        statePairing (p t) (Ry t - Ry' t)) := by
  have Ip := intervalIntegrable_adjointRate (x := x) (p := p) hu
    (by rwa [uIcc_of_le hb]) (by rwa [uIcc_of_le hb])
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  obtain ⟨ACy₁, dy₁⟩ := projected_integral_arc_regularity hb hRy hyEq L₁
  obtain ⟨ACy₂, dy₂⟩ := projected_integral_arc_regularity hb hRy hyEq L₂
  obtain ⟨ACz₁, dz₁⟩ := projected_integral_arc_regularity hb hRy' hy'Eq L₁
  obtain ⟨ACz₂, dz₂⟩ := projected_integral_arc_regularity hb hRy' hy'Eq L₂
  obtain ⟨ACp₁, dp₁⟩ := projected_integral_arc_regularity hb Ip hpEq L₁
  obtain ⟨ACp₂, dp₂⟩ := projected_integral_arc_regularity hb Ip hpEq L₂
  let F := fun t => statePairing (p t) (y t - y' t)
  have hF : AbsolutelyContinuousOnInterval F 0 b :=
    (ACp₁.fun_mul (ACy₁.fun_sub ACz₁)).fun_add (ACp₂.fun_mul (ACy₂.fun_sub ACz₂))
  rw [← hF.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hb, ← ae_restrict_iff' measurableSet_Ioc, restrict_Ioc_eq_restrict_Icc]
  filter_upwards [dy₁, dy₂, dz₁, dz₂, dp₁, dp₂] with t dy₁ dy₂ dz₁ dz₂ dp₁ dp₂
  have dF := (dp₁.mul (dy₁.sub dz₁)).add (dp₂.mul (dy₂.sub dz₂))
  rw [show deriv F t = _ from dF.deriv]
  dsimp [statePairing, L₁, L₂]
  ring

private noncomputable def quadRem (P : Params) (p v w : ℝ × ℝ) : ℝ :=
  p.1 * (-(v.1 * w.1) - (v.1 * w.2 + v.2 * w.1) / 2) +
    P.pr * p.2 * (-(v.1 * w.2 + v.2 * w.1) / 2 - v.2 * w.2)

private theorem rate_error_eq (P : Params) (p x y y' : ℝ × ℝ) (u l l' m m' : ℝ) :
    statePairing (adjointRate P x u p) (y - y') +
        statePairing p ((l • drift P y + m • doseField P y) -
          (l' • drift P y' + m' • doseField P y')) -
      statePairing p ((l - l') • drift P x + (m - m') • doseField P x) =
    (l - l') * statePairing p (drift P y - drift P x) +
      (l' - 1) * statePairing p (drift P y - drift P y') +
      quadRem P p (y - x + (y' - x)) (y - y') +
      (m - m') * statePairing p (doseField P (y - x)) +
      (m' - u) * statePairing p (doseField P (y - y')) := by
  simp only [statePairing, adjointRate, drift, doseField, quadRem, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem abs_mul_le_of_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem abs_statePairing_le (p w : ℝ × ℝ) :
    |statePairing p w| ≤ 2 * ‖p‖ * ‖w‖ := by
  have hp₁ : |p.1| ≤ ‖p‖ := by simpa using norm_fst_le p
  have hp₂ : |p.2| ≤ ‖p‖ := by simpa using norm_snd_le p
  have hw₁ : |w.1| ≤ ‖w‖ := by simpa using norm_fst_le w
  have hw₂ : |w.2| ≤ ‖w‖ := by simpa using norm_snd_le w
  have h₁ := abs_le.mp (abs_mul_le_of_le hp₁ hw₁)
  have h₂ := abs_le.mp (abs_mul_le_of_le hp₂ hw₂)
  unfold statePairing
  exact abs_le.mpr ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

private theorem abs_quadRem_le (P : Params) (p v w : ℝ × ℝ) :
    |quadRem P p v w| ≤ 4 * ‖p‖ * ‖v‖ * ‖w‖ := by
  have hp₁ : |p.1| ≤ ‖p‖ := by simpa using norm_fst_le p
  have hp₂ : |p.2| ≤ ‖p‖ := by simpa using norm_snd_le p
  have hv₁ : |v.1| ≤ ‖v‖ := by simpa using norm_fst_le v
  have hv₂ : |v.2| ≤ ‖v‖ := by simpa using norm_snd_le v
  have hw₁ : |w.1| ≤ ‖w‖ := by simpa using norm_fst_le w
  have hw₂ : |w.2| ≤ ‖w‖ := by simpa using norm_snd_le w
  have h₁₁ := abs_le.mp (abs_mul_le_of_le hv₁ hw₁)
  have h₁₂ := abs_le.mp (abs_mul_le_of_le hv₁ hw₂)
  have h₂₁ := abs_le.mp (abs_mul_le_of_le hv₂ hw₁)
  have h₂₂ := abs_le.mp (abs_mul_le_of_le hv₂ hw₂)
  have hX : |-(v.1 * w.1) - (v.1 * w.2 + v.2 * w.1) / 2| ≤ 2 * (‖v‖ * ‖w‖) :=
    abs_le.mpr ⟨by linarith [h₁₁.2, h₁₂.2, h₂₁.2], by linarith [h₁₁.1, h₁₂.1, h₂₁.1]⟩
  have hY : |-(v.1 * w.2 + v.2 * w.1) / 2 - v.2 * w.2| ≤ 2 * (‖v‖ * ‖w‖) :=
    abs_le.mpr ⟨by linarith [h₂₂.2, h₁₂.2, h₂₁.2], by linarith [h₂₂.1, h₁₂.1, h₂₁.1]⟩
  have hpr : |P.pr * p.2| ≤ ‖p‖ := by
    rw [abs_mul, abs_of_nonneg P.pr_nonneg]
    nlinarith [P.pr_lt_one, abs_nonneg p.2, P.pr_nonneg]
  have hA := abs_le.mp (abs_mul_le_of_le hp₁ hX)
  have hB := abs_le.mp (abs_mul_le_of_le hpr hY)
  unfold quadRem
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [hA.1, hA.2, hB.1, hB.2]

private theorem abs_rate_error_le (P : Params) {Kf : ℝ}
    (hL : ∀ y ∈ boxSet, ∀ y' ∈ boxSet, ‖drift P y - drift P y'‖ ≤ Kf * ‖y - y'‖)
    {p x y y' : ℝ × ℝ} (hx : x ∈ boxSet) (hy : y ∈ boxSet) (hy' : y' ∈ boxSet)
    (u l l' m m' : ℝ) :
    |statePairing (adjointRate P x u p) (y - y') +
        statePairing p ((l • drift P y + m • doseField P y) -
          (l' • drift P y' + m' • doseField P y')) -
      statePairing p ((l - l') • drift P x + (m - m') • doseField P x)| ≤
    2 * ‖p‖ * (|l - l'| * (Kf * ‖y - x‖) + |l' - 1| * (Kf * ‖y - y'‖) +
      2 * ((‖y - x‖ + ‖y' - x‖) * ‖y - y'‖) + |m - m'| * ((P.α + P.d) * ‖y - x‖) +
      |m' - u| * ((P.α + P.d) * ‖y - y'‖)) := by
  rw [rate_error_eq]
  have hαd : 0 ≤ P.α + P.d := by linarith [P.α_nonneg, P.d_pos]
  have hp := norm_nonneg p
  have hS {w : ℝ × ℝ} {W : ℝ} (hw : ‖w‖ ≤ W) : |statePairing p w| ≤ 2 * ‖p‖ * W :=
    (abs_statePairing_le p w).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have h₁ := abs_le.mp (abs_mul_le_of_le (le_refl |l - l'|) (hS (hL y hy x hx)))
  have h₂ := abs_le.mp (abs_mul_le_of_le (le_refl |l' - 1|) (hS (hL y hy y' hy')))
  have h₃ := abs_le.mp ((abs_quadRem_le P p (y - x + (y' - x)) (y - y')).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
      (norm_nonneg _)))
  have h₄ := abs_le.mp (abs_mul_le_of_le (le_refl |m - m'|) (hS (norm_doseField_le P (y - x))))
  have h₅ := abs_le.mp (abs_mul_le_of_le (le_refl |m' - u|) (hS (norm_doseField_le P (y - y'))))
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith [h₁.1, h₂.1, h₃.1, h₄.1, h₅.1]
  · nlinarith [h₁.2, h₂.2, h₃.2, h₄.2, h₅.2]

private theorem sRate_of_mem {P : Params} {y : ℝ × ℝ} (hy : y ∈ boxSet) (l m : ℝ) :
    sRate P l m y = l • drift P y + m • doseField P y := by
  rw [sRate, boxProj_of_mem hy]

/-! ### A four-parameter family of rescaled, convexly perturbed doses -/

private def famL (lam a : Fin 4 → ℝ) : ℝ := 1 + ∑ j, a j * lam j

private def famM (u : ℝ → ℝ) (φ : Fin 4 → ℝ → ℝ) (a : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  u s + ∑ j, a j * φ j s

private theorem abs_sum_fin4_le (c : Fin 4 → ℝ) {w : Fin 4 → ℝ} {W : ℝ}
    (hw : ∀ j, |w j| ≤ W) : |∑ j, c j * w j| ≤ 4 * (‖c‖ * W) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ j ∈ Finset.univ, |c j * w j| ≤ ‖c‖ * W := fun j _ =>
    abs_mul_le_of_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm c j) (hw j)
  refine (Finset.sum_le_sum h).trans ?_
  simp

private theorem famL_sub (lam a a' : Fin 4 → ℝ) :
    famL lam a - famL lam a' = ∑ j, (a - a') j * lam j := by
  simp only [famL, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem famM_sub (u : ℝ → ℝ) (φ : Fin 4 → ℝ → ℝ) (a a' : Fin 4 → ℝ) (s : ℝ) :
    famM u φ a s - famM u φ a' s = ∑ j, (a - a') j * φ j s := by
  simp only [famM, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem famL_zero (lam : Fin 4 → ℝ) : famL lam 0 = 1 := by
  simp [famL]

private theorem famM_zero (u : ℝ → ℝ) (φ : Fin 4 → ℝ → ℝ) : famM u φ 0 = u := by
  funext s
  simp [famM]

private theorem abs_famL_sub_le {lam : Fin 4 → ℝ} (hlam : ∀ j, |lam j| ≤ 1)
    (a a' : Fin 4 → ℝ) : |famL lam a - famL lam a'| ≤ 4 * ‖a - a'‖ := by
  rw [famL_sub]
  simpa using abs_sum_fin4_le (a - a') hlam

private theorem abs_famM_sub_le {M : ℝ} {u : ℝ → ℝ} {φ : Fin 4 → ℝ → ℝ}
    (hφ : ∀ j s, |φ j s| ≤ M) (a a' : Fin 4 → ℝ) (s : ℝ) :
    |famM u φ a s - famM u φ a' s| ≤ 4 * (‖a - a'‖ * M) := by
  rw [famM_sub]
  exact abs_sum_fin4_le (a - a') fun j => hφ j s

private theorem abs_famM_le {M : ℝ} {u : ℝ → ℝ} {φ : Fin 4 → ℝ → ℝ} (hu : ∀ s, |u s| ≤ M)
    (hφ : ∀ j s, |φ j s| ≤ M) (a : Fin 4 → ℝ) (s : ℝ) :
    |famM u φ a s| ≤ M + 4 * (‖a‖ * M) := by
  have h := abs_famM_sub_le (u := u) hφ a 0 s
  rw [famM_zero, sub_zero] at h
  have h' := abs_sub_abs_le_abs_sub (famM u φ a s) (u s)
  linarith [hu s]

private theorem measurable_famM {u : ℝ → ℝ} (hu : Measurable u) {φ : Fin 4 → ℝ → ℝ}
    (hφ : ∀ j, Measurable (φ j)) (a : Fin 4 → ℝ) : Measurable (famM u φ a) :=
  hu.add (Finset.measurable_sum _ fun j _ => (hφ j).const_mul (a j))

private noncomputable def famC (P : Params) (Kf Bf b : ℝ) : ℝ :=
  (4 * Bf + 8 * P.M * (P.α + P.d)) * b * Real.exp ((5 * Kf + 5 * P.M * (P.α + P.d)) * b)

private theorem famC_nonneg (P : Params) {Kf Bf b : ℝ} (hBf : 0 ≤ Bf) (hb : 0 ≤ b) :
    0 ≤ famC P Kf Bf b := by
  have := P.M_pos
  have := P.α_nonneg
  have := P.d_pos
  unfold famC
  positivity

private theorem fam_sol_dist_le {P : Params} {Kf Bf : ℝ} (hKf : 0 ≤ Kf) (hBf0 : 0 ≤ Bf)
    (hL : ∀ y ∈ boxSet, ∀ y' ∈ boxSet, ‖drift P y - drift P y'‖ ≤ Kf * ‖y - y'‖)
    (hB : ∀ y ∈ boxSet, ‖drift P y‖ ≤ Bf) {u : ℝ → ℝ} (hu : IsAdmissible P u)
    {lam : Fin 4 → ℝ} (hlam : ∀ j, |lam j| ≤ 1) {φ : Fin 4 → ℝ → ℝ}
    (hφm : ∀ j, Measurable (φ j)) (hφ : ∀ j s, |φ j s| ≤ P.M) {b : ℝ} (hb : 0 ≤ b)
    {a a' : Fin 4 → ℝ} (ha' : ‖a'‖ ≤ 1) {y y' : ℝ → ℝ × ℝ}
    (hy : ContinuousOn y (Icc 0 b)) (hy' : ContinuousOn y' (Icc 0 b))
    (hyEq : ∀ t ∈ Icc 0 b,
      y t = y 0 + ∫ s in (0 : ℝ)..t, sRate P (famL lam a) (famM u φ a s) (y s))
    (hy'Eq : ∀ t ∈ Icc 0 b,
      y' t = y' 0 + ∫ s in (0 : ℝ)..t, sRate P (famL lam a') (famM u φ a' s) (y' s))
    (h0 : y 0 = y' 0) :
    ∀ t ∈ Icc 0 b, ‖y t - y' t‖ ≤ famC P Kf Bf b * ‖a - a'‖ := by
  have hM := P.M_pos
  have hαd : 0 ≤ P.α + P.d := by linarith [P.α_nonneg, P.d_pos]
  have huM : ∀ s, |u s| ≤ P.M := fun s =>
    abs_le.mpr ⟨by linarith [(hu.mem_Icc s).1], (hu.mem_Icc s).2⟩
  have hyb : ContinuousOn y (uIcc 0 b) := by rwa [uIcc_of_le hb]
  have hy'b : ContinuousOn y' (uIcc 0 b) := by rwa [uIcc_of_le hb]
  have hR := intervalIntegrable_sRate (P := P) (l := famL lam a)
    (measurable_famM hu.measurable hφm a) (abs_famM_le huM hφ a) hyb
  have hR' := intervalIntegrable_sRate (P := P) (l := famL lam a')
    (measurable_famM hu.measurable hφm a') (abs_famM_le huM hφ a') hy'b
  have hl' : |famL lam a'| ≤ 5 := by
    have h := abs_famL_sub_le hlam a' 0
    rw [famL_zero, sub_zero] at h
    have h' := abs_sub_abs_le_abs_sub (famL lam a') 1
    rw [abs_one] at h'
    linarith
  have hda := norm_nonneg (a - a')
  have h := norm_sub_le_of_rates hb (K := 5 * Kf + 5 * P.M * (P.α + P.d))
    (D := ‖a - a'‖ * (4 * Bf + 8 * P.M * (P.α + P.d))) (by positivity) (by positivity)
    hy hy' hR hR' hyEq hy'Eq h0 (fun s _ => ?_)
  · intro t ht
    refine (h t ht).trans (le_of_eq ?_)
    unfold famC
    ring
  refine (norm_sRate_sub_le hL hB hKf _ _ _ _ _ _).trans ?_
  have hm' : |famM u φ a' s| ≤ 5 * P.M := by
    have := abs_famM_le huM hφ a' s
    nlinarith [norm_nonneg a']
  have h₁ : (|famL lam a'| * Kf + |famM u φ a' s| * (P.α + P.d)) * ‖y s - y' s‖ ≤
      (5 * Kf + 5 * P.M * (P.α + P.d)) * ‖y s - y' s‖ :=
    mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hl' hKf)
      (mul_le_mul_of_nonneg_right hm' hαd)) (norm_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_right (abs_famL_sub_le hlam a a') hBf0
  have h₃ := mul_le_mul_of_nonneg_right (abs_famM_sub_le (u := u) hφ a a' s)
    (by positivity : (0 : ℝ) ≤ 2 * (P.α + P.d))
  nlinarith

private theorem intervalIntegrable_statePairing' {p w : ℝ → ℝ × ℝ} {a b : ℝ}
    (hp : IntervalIntegrable p volume a b) (hw : ContinuousOn w (uIcc a b)) :
    IntervalIntegrable (fun s => statePairing (p s) (w s)) volume a b := by
  have h₁ : IntervalIntegrable (fun s => (p s).1) volume a b :=
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hp.1,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hp.2⟩
  have h₂ : IntervalIntegrable (fun s => (p s).2) volume a b :=
    ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hp.1,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hp.2⟩
  exact (h₁.mul_continuousOn hw.fst).add (h₂.mul_continuousOn hw.snd)

private theorem intervalIntegrable_variation {P : Params} {x : ℝ → ℝ × ℝ} {a b l : ℝ}
    {m : ℝ → ℝ} (hm : Measurable m) {B : ℝ} (hB : ∀ s, |m s| ≤ B)
    (hx : ContinuousOn x (uIcc a b)) :
    IntervalIntegrable (fun s => l • drift P (x s) + m s • doseField P (x s)) volume a b := by
  have hd : Continuous (drift P) := by unfold drift; fun_prop
  have hg : Continuous (doseField P) := by unfold doseField; fun_prop
  exact ((hd.comp_continuousOn hx).const_smul l).intervalIntegrable.add
    ((intervalIntegrable_of_abs_le hm hB a b).smul_continuousOn (hg.comp_continuousOn hx))

private theorem pair_approx {P : Params} {Kf : ℝ} (hKf : 0 ≤ Kf)
    (hL : ∀ y ∈ boxSet, ∀ y' ∈ boxSet, ‖drift P y - drift P y'‖ ≤ Kf * ‖y - y'‖)
    {u : ℝ → ℝ} (hu : IsAdmissible P u) {x p y y' : ℝ → ℝ × ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hx : ContinuousOn x (Icc 0 b)) (hp : ContinuousOn p (Icc 0 b))
    (hpEq : ∀ t ∈ Icc 0 b, p t = p 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p s))
    {l l' : ℝ} {m m' : ℝ → ℝ} (hm : Measurable m) (hm' : Measurable m') {B : ℝ}
    (hmB : ∀ s, |m s| ≤ B) (hm'B : ∀ s, |m' s| ≤ B)
    (hy : ContinuousOn y (Icc 0 b)) (hy' : ContinuousOn y' (Icc 0 b))
    (hyEq : ∀ t ∈ Icc 0 b, y t = y 0 + ∫ s in (0 : ℝ)..t, sRate P l (m s) (y s))
    (hy'Eq : ∀ t ∈ Icc 0 b, y' t = y' 0 + ∫ s in (0 : ℝ)..t, sRate P l' (m' s) (y' s))
    (h0 : y 0 = y' 0) (hxB : ∀ s ∈ Icc 0 b, x s ∈ boxSet)
    (hyB : ∀ s ∈ Icc 0 b, y s ∈ boxSet) (hy'B : ∀ s ∈ Icc 0 b, y' s ∈ boxSet)
    {Pb r₁ e₁ dl r₂ dm r₃ : ℝ} (hPb : ∀ s ∈ Icc 0 b, ‖p s‖ ≤ Pb)
    (hr₁ : ∀ s ∈ Icc 0 b, ‖y s - x s‖ ≤ r₁) (hr₁' : ∀ s ∈ Icc 0 b, ‖y' s - x s‖ ≤ r₁)
    (he₁ : ∀ s ∈ Icc 0 b, ‖y s - y' s‖ ≤ e₁) (hdl : |l - l'| ≤ dl) (hr₂ : |l' - 1| ≤ r₂)
    (hdm : ∀ s, |m s - m' s| ≤ dm) (hr₃ : ∀ s, |m' s - u s| ≤ r₃) :
    |statePairing (p b) (y b - y' b) - ∫ s in (0 : ℝ)..b,
        statePairing (p s) ((l - l') • drift P (x s) + (m s - m' s) • doseField P (x s))| ≤
      b * (2 * Pb * (dl * (Kf * r₁) + r₂ * (Kf * e₁) + 2 * ((r₁ + r₁) * e₁) +
        dm * ((P.α + P.d) * r₁) + r₃ * ((P.α + P.d) * e₁))) := by
  have hyb : ContinuousOn y (uIcc 0 b) := by rwa [uIcc_of_le hb]
  have hy'b : ContinuousOn y' (uIcc 0 b) := by rwa [uIcc_of_le hb]
  have hxb : ContinuousOn x (uIcc 0 b) := by rwa [uIcc_of_le hb]
  have hpb : ContinuousOn p (uIcc 0 b) := by rwa [uIcc_of_le hb]
  have hRy := intervalIntegrable_sRate (P := P) (l := l) hm hmB hyb
  have hRy' := intervalIntegrable_sRate (P := P) (l := l') hm' hm'B hy'b
  have Ip := intervalIntegrable_adjointRate (x := x) (p := p) hu hxb hpb
  have hinc := paired_increment hb hu hx hp hRy hRy' hyEq hy'Eq hpEq
  have hz : statePairing (p 0) (y 0 - y' 0) = 0 := by
    rw [h0, sub_self]
    simp [statePairing]
  rw [hz, sub_zero] at hinc
  have hI₁ : IntervalIntegrable (fun t => statePairing (adjointRate P (x t) (u t) (p t))
      (y t - y' t) + statePairing (p t) (sRate P l (m t) (y t) - sRate P l' (m' t) (y' t)))
      volume 0 b :=
    (intervalIntegrable_statePairing' Ip (hyb.sub hy'b)).add
      (intervalIntegrable_statePairing hpb (hRy.sub hRy'))
  have hI₂ : IntervalIntegrable (fun s => statePairing (p s)
      ((l - l') • drift P (x s) + (m s - m' s) • doseField P (x s))) volume 0 b :=
    intervalIntegrable_statePairing hpb (intervalIntegrable_variation (hm.sub hm')
      (B := B + B) (fun s => (abs_sub _ _).trans (add_le_add (hmB s) (hm'B s))) hxb)
  rw [hinc, ← intervalIntegral.integral_sub hI₁ hI₂, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 2 * Pb * (dl * (Kf * r₁) + r₂ * (Kf * e₁) + 2 * ((r₁ + r₁) * e₁) +
        dm * ((P.α + P.d) * r₁) + r₃ * ((P.α + P.d) * e₁))) fun s hs => ?_).trans
    (le_of_eq ?_)
  swap
  · rw [sub_zero, abs_of_nonneg hb]
    ring
  rw [uIoc_of_le hb] at hs
  have hs' : s ∈ Icc 0 b := ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, sRate_of_mem (hyB s hs'), sRate_of_mem (hy'B s hs')]
  refine (abs_rate_error_le P hL (hxB s hs') (hyB s hs') (hy'B s hs') _ _ _ _ _).trans ?_
  have hαd : 0 ≤ P.α + P.d := by linarith [P.α_nonneg, P.d_pos]
  have hr₁0 : 0 ≤ r₁ := (norm_nonneg _).trans (hr₁ s hs')
  have he₁0 : 0 ≤ e₁ := (norm_nonneg _).trans (he₁ s hs')
  have hdl0 : 0 ≤ dl := (abs_nonneg _).trans hdl
  have hr₂0 : 0 ≤ r₂ := (abs_nonneg _).trans hr₂
  have hdm0 : 0 ≤ dm := (abs_nonneg _).trans (hdm s)
  have hr₃0 : 0 ≤ r₃ := (abs_nonneg _).trans (hr₃ s)
  have hP0 : 0 ≤ 2 * Pb := by linarith [norm_nonneg (p s), hPb s hs']
  have k₁ : |l - l'| * (Kf * ‖y s - x s‖) ≤ dl * (Kf * r₁) :=
    mul_le_mul hdl (mul_le_mul_of_nonneg_left (hr₁ s hs') hKf) (by positivity) hdl0
  have k₂ : |l' - 1| * (Kf * ‖y s - y' s‖) ≤ r₂ * (Kf * e₁) :=
    mul_le_mul hr₂ (mul_le_mul_of_nonneg_left (he₁ s hs') hKf) (by positivity) hr₂0
  have k₃ : (‖y s - x s‖ + ‖y' s - x s‖) * ‖y s - y' s‖ ≤ (r₁ + r₁) * e₁ :=
    mul_le_mul (add_le_add (hr₁ s hs') (hr₁' s hs')) (he₁ s hs') (norm_nonneg _)
      (by linarith)
  have k₄ : |m s - m' s| * ((P.α + P.d) * ‖y s - x s‖) ≤ dm * ((P.α + P.d) * r₁) :=
    mul_le_mul (hdm s) (mul_le_mul_of_nonneg_left (hr₁ s hs') hαd) (by positivity) hdm0
  have k₅ : |m' s - u s| * ((P.α + P.d) * ‖y s - y' s‖) ≤ r₃ * ((P.α + P.d) * e₁) :=
    mul_le_mul (hr₃ s) (mul_le_mul_of_nonneg_left (he₁ s hs') hαd) (by positivity) hr₃0
  refine mul_le_mul (by linarith [hPb s hs']) (by linarith) (by positivity) hP0

private theorem traj_eq_sRate {P : Params} {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hu : IsAdmissible P u) (hx : IsTrajectory P u x) {b : ℝ}
    (hxB : ∀ s ∈ Icc 0 b, x s ∈ boxSet) :
    ∀ t ∈ Icc 0 b, x t = x 0 + ∫ s in (0 : ℝ)..t, sRate P 1 (u s) (x s) := by
  intro t ht
  have hsub : uIcc 0 t ⊆ Icc 0 b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have huM : ∀ s, |u s| ≤ P.M := fun s =>
    abs_le.mpr ⟨by linarith [(hu.mem_Icc s).1, P.M_pos], (hu.mem_Icc s).2⟩
  have hI : IntervalIntegrable (fun s => sRate P 1 (u s) (x s)) volume 0 t :=
    intervalIntegrable_sRate hu.measurable huM
      (hx.continuousOn.mono (hsub.trans Icc_subset_Ici_self))
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, hx.fst_eq t ht.1]
    congr 1
    refine Eq.trans ?_ ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hI)
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp [sRate_of_mem (hxB s (hsub hs))]
  · rw [Prod.snd_add, hx.snd_eq t ht.1]
    congr 1
    refine Eq.trans ?_ ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hI)
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp [sRate_of_mem (hxB s (hsub hs))]

private theorem components_of_vector_eq {y R : ℝ → ℝ × ℝ} {S : ℝ}
    (hR : ∀ t ∈ Icc 0 S, IntervalIntegrable R volume 0 t)
    (h : ∀ t ∈ Icc 0 S, y t = y 0 + ∫ s in (0 : ℝ)..t, R s) :
    (∀ t ∈ Icc 0 S, (y t).1 = (y 0).1 + ∫ s in (0 : ℝ)..t, (R s).1) ∧
      ∀ t ∈ Icc 0 S, (y t).2 = (y 0).2 + ∫ s in (0 : ℝ)..t, (R s).2 := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [h t ht, Prod.fst_add]
    congr 1
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm (hR t ht)).symm
  · rw [h t ht, Prod.snd_add]
    congr 1
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm (hR t ht)).symm

/-! ### No rescaled competitor reaches the same state later -/

private def variationField (P : Params) (x : ℝ → ℝ × ℝ) (lam : Fin 4 → ℝ)
    (φ : Fin 4 → ℝ → ℝ) (c : Fin 4 → ℝ) (s : ℝ) : ℝ × ℝ :=
  (∑ j, c j * lam j) • drift P (x s) + (∑ j, c j * φ j s) • doseField P (x s)

private noncomputable def variationVec (P : Params) (x : ℝ → ℝ × ℝ) (lam : Fin 4 → ℝ)
    (φ : Fin 4 → ℝ → ℝ) (p₁ p₂ : ℝ → ℝ × ℝ) (b : ℝ) (c : Fin 4 → ℝ) : ℝ × ℝ :=
  (∫ s in (0 : ℝ)..b, statePairing (p₁ s) (variationField P x lam φ c s),
    ∫ s in (0 : ℝ)..b, statePairing (p₂ s) (variationField P x lam φ c s))

private theorem statePairing_add (p w w' : ℝ × ℝ) :
    statePairing p (w + w') = statePairing p w + statePairing p w' := by
  unfold statePairing
  simp only [Prod.fst_add, Prod.snd_add]
  ring

private theorem statePairing_smul (p w : ℝ × ℝ) (r : ℝ) :
    statePairing p (r • w) = r * statePairing p w := by
  unfold statePairing
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem variationField_add (P : Params) (x : ℝ → ℝ × ℝ) (lam : Fin 4 → ℝ)
    (φ : Fin 4 → ℝ → ℝ) (c c' : Fin 4 → ℝ) (s : ℝ) :
    variationField P x lam φ (c + c') s =
      variationField P x lam φ c s + variationField P x lam φ c' s := by
  simp only [variationField, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul]
  abel

private theorem variationField_smul (P : Params) (x : ℝ → ℝ × ℝ) (lam : Fin 4 → ℝ)
    (φ : Fin 4 → ℝ → ℝ) (r : ℝ) (c : Fin 4 → ℝ) (s : ℝ) :
    variationField P x lam φ (r • c) s = r • variationField P x lam φ c s := by
  simp only [variationField, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, smul_add,
    mul_smul]

private theorem intervalIntegrable_pairing_variationField {P : Params} {x p : ℝ → ℝ × ℝ}
    {lam : Fin 4 → ℝ} {φ : Fin 4 → ℝ → ℝ} (hφm : ∀ j, Measurable (φ j)) {M : ℝ}
    (hφ : ∀ j s, |φ j s| ≤ M) {b : ℝ} (hx : ContinuousOn x (uIcc 0 b))
    (hp : ContinuousOn p (uIcc 0 b)) (c : Fin 4 → ℝ) :
    IntervalIntegrable (fun s => statePairing (p s) (variationField P x lam φ c s)) volume 0 b :=
  intervalIntegrable_statePairing hp (intervalIntegrable_variation
    (m := fun s => ∑ j, c j * φ j s) (Finset.measurable_sum _ fun j _ => (hφm j).const_mul _)
    (fun s => abs_sum_fin4_le c fun j => hφ j s) hx)

private theorem variationVec_add {P : Params} {x p₁ p₂ : ℝ → ℝ × ℝ} {lam : Fin 4 → ℝ}
    {φ : Fin 4 → ℝ → ℝ} (hφm : ∀ j, Measurable (φ j)) {M : ℝ} (hφ : ∀ j s, |φ j s| ≤ M)
    {b : ℝ} (hx : ContinuousOn x (uIcc 0 b)) (hp₁ : ContinuousOn p₁ (uIcc 0 b))
    (hp₂ : ContinuousOn p₂ (uIcc 0 b)) (c c' : Fin 4 → ℝ) :
    variationVec P x lam φ p₁ p₂ b (c + c') =
      variationVec P x lam φ p₁ p₂ b c + variationVec P x lam φ p₁ p₂ b c' := by
  simp only [variationVec, variationField_add, statePairing_add, Prod.mk_add_mk]
  rw [intervalIntegral.integral_add (intervalIntegrable_pairing_variationField hφm hφ hx hp₁ c)
      (intervalIntegrable_pairing_variationField hφm hφ hx hp₁ c'),
    intervalIntegral.integral_add (intervalIntegrable_pairing_variationField hφm hφ hx hp₂ c)
      (intervalIntegrable_pairing_variationField hφm hφ hx hp₂ c')]

private theorem variationVec_smul (P : Params) (x p₁ p₂ : ℝ → ℝ × ℝ) (lam : Fin 4 → ℝ)
    (φ : Fin 4 → ℝ → ℝ) (b r : ℝ) (c : Fin 4 → ℝ) :
    variationVec P x lam φ p₁ p₂ b (r • c) = r • variationVec P x lam φ p₁ p₂ b c := by
  simp only [variationVec, variationField_smul, statePairing_smul,
    intervalIntegral.integral_const_mul, Prod.smul_mk, smul_eq_mul]

private theorem mem_box_of_near_simplex {y z : ℝ × ℝ} (hz : z ∈ simplex)
    (hyz : ‖y - z‖ ≤ 1 / 2) : y ∈ boxSet := by
  have h₁ : |y.1 - z.1| ≤ ‖y - z‖ := by simpa using norm_fst_le (y - z)
  have h₂ : |y.2 - z.2| ≤ ‖y - z‖ := by simpa using norm_snd_le (y - z)
  have a₁ := abs_le.mp (h₁.trans hyz)
  have a₂ := abs_le.mp (h₂.trans hyz)
  obtain ⟨hz₁, hz₂, hz₃⟩ := hz
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem tumourVolume_le_add_norm (y z : ℝ × ℝ) :
    tumourVolume y ≤ tumourVolume z + 2 * ‖y - z‖ := by
  have h₁ : |y.1 - z.1| ≤ ‖y - z‖ := by simpa using norm_fst_le (y - z)
  have h₂ : |y.2 - z.2| ≤ ‖y - z‖ := by simpa using norm_snd_le (y - z)
  unfold tumourVolume
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).2]

private theorem scale_choice {C₁ C₂ η Kinv N : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hη : 0 < η)
    (hK : 0 < Kinv) (hN : 1 ≤ N) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 3 ∧ C₁ * R ≤ 1 / 2 ∧ 2 * (C₁ * R) ≤ η ∧
      C₂ * R * (N + 1) ≤ Kinv := by
  have hD₁ : 0 < 2 * C₁ + 2 := by linarith
  have hD₂ : 0 < C₂ * (N + 1) + 1 := by
    have := mul_nonneg hC₂ (by linarith : (0 : ℝ) ≤ N + 1)
    linarith
  refine ⟨min (min (1 / 3) (1 / (2 * C₁ + 2))) (min (η / (2 * C₁ + 2))
    (Kinv / (C₂ * (N + 1) + 1))), ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · have h : min (min (1 / 3) (1 / (2 * C₁ + 2))) (min (η / (2 * C₁ + 2))
        (Kinv / (C₂ * (N + 1) + 1))) ≤ 1 / (2 * C₁ + 2) :=
      (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hD₁] at h
    have h0 : 0 ≤ min (min (1 / 3) (1 / (2 * C₁ + 2))) (min (η / (2 * C₁ + 2))
        (Kinv / (C₂ * (N + 1) + 1))) :=
      le_min (le_min (by norm_num) (by positivity)) (le_min (by positivity) (by positivity))
    nlinarith
  · have h : min (min (1 / 3) (1 / (2 * C₁ + 2))) (min (η / (2 * C₁ + 2))
        (Kinv / (C₂ * (N + 1) + 1))) ≤ η / (2 * C₁ + 2) :=
      (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hD₁] at h
    have h0 : 0 ≤ min (min (1 / 3) (1 / (2 * C₁ + 2))) (min (η / (2 * C₁ + 2))
        (Kinv / (C₂ * (N + 1) + 1))) :=
      le_min (le_min (by norm_num) (by positivity)) (le_min (by positivity) (by positivity))
    nlinarith
  · have h : min (min (1 / 3) (1 / (2 * C₁ + 2))) (min (η / (2 * C₁ + 2))
        (Kinv / (C₂ * (N + 1) + 1))) ≤ Kinv / (C₂ * (N + 1) + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hD₂] at h
    have h0 : 0 ≤ min (min (1 / 3) (1 / (2 * C₁ + 2))) (min (η / (2 * C₁ + 2))
        (Kinv / (C₂ * (N + 1) + 1))) :=
      le_min (le_min (by norm_num) (by positivity)) (le_min (by positivity) (by positivity))
    nlinarith

private theorem famM_bounds {P : Params} {u : ℝ → ℝ} (hu : IsAdmissible P u)
    {φ : Fin 4 → ℝ → ℝ} (hφ0 : φ 0 = u)
    (hφS : ∀ j : Fin 4, j ≠ 0 → ∀ s, -u s ≤ φ j s ∧ φ j s ≤ P.M - u s)
    {a : Fin 4 → ℝ} (haS : ∀ j : Fin 4, j ≠ 0 → 0 ≤ a j) (hsum : a 1 + a 2 + a 3 ≤ 1 + a 0)
    (s : ℝ) : 0 ≤ famM u φ a s ∧ famM u φ a s ≤ (1 + a 0) * P.M := by
  have hmA : famM u φ a s = (1 + a 0) * u s + (a 1 * φ 1 s + a 2 * φ 2 s + a 3 * φ 3 s) := by
    rw [famM, Fin.sum_univ_four, hφ0]
    ring
  have hu0 := (hu.mem_Icc s).1
  have hu1 := (hu.mem_Icc s).2
  have l₁ := mul_le_mul_of_nonneg_left (hφS 1 (by decide) s).1 (haS 1 (by decide))
  have l₂ := mul_le_mul_of_nonneg_left (hφS 2 (by decide) s).1 (haS 2 (by decide))
  have l₃ := mul_le_mul_of_nonneg_left (hφS 3 (by decide) s).1 (haS 3 (by decide))
  have u₁ := mul_le_mul_of_nonneg_left (hφS 1 (by decide) s).2 (haS 1 (by decide))
  have u₂ := mul_le_mul_of_nonneg_left (hφS 2 (by decide) s).2 (haS 2 (by decide))
  have u₃ := mul_le_mul_of_nonneg_left (hφS 3 (by decide) s).2 (haS 3 (by decide))
  have k₁ := mul_le_mul_of_nonneg_right hsum hu0
  have k₂ := mul_le_mul_of_nonneg_right hsum (by linarith : 0 ≤ P.M - u s)
  rw [hmA]
  constructor
  · linarith
  · linarith

private theorem rescaled_competitor_contra {P : Params} {x₀ : ℝ × ℝ} {u : ℝ → ℝ}
    {x : ℝ → ℝ × ℝ} {T b : ℝ} (hopt : IsTimeOptimal P x₀ u x T) (hb : 0 < b) (hbT : b ≤ T)
    {lam : Fin 4 → ℝ} (hlam0 : lam 0 = 1) (hlamS : ∀ j : Fin 4, j ≠ 0 → lam j = 0)
    {φ : Fin 4 → ℝ → ℝ} (hφ0 : φ 0 = u) (hφm : ∀ j, Measurable (φ j))
    (hφS : ∀ j : Fin 4, j ≠ 0 → ∀ s, -u s ≤ φ j s ∧ φ j s ≤ P.M - u s)
    {a : Fin 4 → ℝ} (ha0 : 0 < a 0) (haS : ∀ j : Fin 4, j ≠ 0 → 0 ≤ a j)
    (hsum : a 1 + a 2 + a 3 ≤ 1 + a 0) {y : ℝ → ℝ × ℝ} (hyc : ContinuousOn y (Icc 0 b))
    (hyEq : ∀ t ∈ Icc 0 b,
      y t = x₀ + ∫ s in (0 : ℝ)..t, sRate P (famL lam a) (famM u φ a s) (y s))
    (hyB : ∀ s ∈ Icc 0 b, y s ∈ boxSet) (hyV : ∀ s ∈ Icc 0 b, tumourVolume (y s) ≤ P.Vc)
    (hyb : y b = x b) : False := by
  have hu := hopt.admissible
  have hy0 : y 0 = x₀ := by simpa using hyEq 0 ⟨le_rfl, hb.le⟩
  set lamA := famL lam a with hlamAdef
  have hlamA : lamA = 1 + a 0 := by
    rw [hlamAdef, famL, Fin.sum_univ_four, hlam0, hlamS 1 (by decide), hlamS 2 (by decide),
      hlamS 3 (by decide)]
    ring
  have hlamA0 : 0 < lamA := by linarith
  let w : ℝ → ℝ := fun t => famM u φ a (t / lamA) / lamA
  have hw : IsAdmissible P w := by
    refine ⟨((measurable_famM hu.measurable hφm a).comp (measurable_id.div_const _)).div_const _,
      fun t => ⟨div_nonneg (famM_bounds hu hφ0 hφS haS hsum _).1 hlamA0.le, ?_⟩⟩
    rw [div_le_iff₀ hlamA0, mul_comm, hlamA]
    exact (famM_bounds hu hφ0 hφS haS hsum _).2
  have hwB : ∀ t, |w t| ≤ P.M := fun t =>
    abs_le.mpr ⟨by linarith [(hw.mem_Icc t).1, P.M_pos], (hw.mem_Icc t).2⟩
  let z : ℝ → ℝ × ℝ := fun t => y (t / lamA)
  set S := lamA * b with hSdef
  have hS0 : 0 ≤ S := mul_nonneg hlamA0.le hb.le
  have hdivmem : ∀ t ∈ Icc 0 S, t / lamA ∈ Icc 0 b := fun t ht =>
    ⟨div_nonneg ht.1 hlamA0.le, by rw [div_le_iff₀ hlamA0, mul_comm]; exact ht.2⟩
  have hzc : ContinuousOn z (Icc 0 S) :=
    hyc.comp (continuousOn_id.div_const _) hdivmem
  have hz0 : z 0 = x₀ := by
    change y (0 / lamA) = x₀
    rw [zero_div, hy0]
  have hzS : z S = x b := by
    change y (lamA * b / lamA) = x b
    rw [mul_div_cancel_left₀ _ hlamA0.ne']
    exact hyb
  let H : ℝ → ℝ × ℝ := fun s => drift P (z s) + w s • doseField P (z s)
  have hHint : ∀ t ∈ Icc 0 S, IntervalIntegrable H volume 0 t := by
    intro t ht
    have hzt : ContinuousOn z (uIcc 0 t) := hzc.mono (by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2)
    have hd : Continuous (drift P) := by unfold drift; fun_prop
    have hg : Continuous (doseField P) := by unfold doseField; fun_prop
    exact (hd.comp_continuousOn hzt).intervalIntegrable.add
      ((intervalIntegrable_of_abs_le hw.measurable hwB 0 t).smul_continuousOn
        (hg.comp_continuousOn hzt))
  have hvec : ∀ t ∈ Icc 0 S, z t = z 0 + ∫ s in (0 : ℝ)..t, H s := by
    intro t ht
    have hcongr : ∀ s ∈ uIcc 0 t,
        sRate P lamA (famM u φ a (s / lamA)) (y (s / lamA)) = lamA • H s := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hs' : s ∈ Icc 0 S := ⟨hs.1, hs.2.trans ht.2⟩
      rw [sRate_of_mem (hyB _ (hdivmem s hs'))]
      simp only [H, w, z, smul_add, smul_smul]
      congr 2
      field_simp
    have hsub := intervalIntegral.integral_comp_div
      (fun r => sRate P lamA (famM u φ a r) (y r)) hlamA0.ne' (a := 0) (b := t)
    rw [zero_div, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul] at hsub
    change y (t / lamA) = y (0 / lamA) + _
    rw [zero_div, hy0, hyEq (t / lamA) (hdivmem t ht)]
    congr 1
    exact (smul_right_injective (ℝ × ℝ) hlamA0.ne' hsub).symm
  obtain ⟨hz₁, hz₂⟩ := components_of_vector_eq hHint hvec
  have hzbelow : IsBelowCritical P z S := fun t ht => hyV _ (hdivmem t ht)
  have hle := prefix_time_upper_bound hopt ⟨hb.le, hbT⟩ hS0 hw hzc hz0 hzS
    (fun t ht => by simpa [H] using hz₁ t ht) (fun t ht => by simpa [H] using hz₂ t ht) hzbelow
  rw [hSdef, hlamA] at hle
  have := mul_pos ha0 hb
  linarith

private theorem no_rescaled_gain {P : Params} {x₀ : ℝ × ℝ} {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    {T b η : ℝ} (hopt : IsTimeOptimal P x₀ u x T) (hx₀ : x₀ ∈ preFailureRegion P)
    (hb : 0 < b) (hbT : b ≤ T) (hη : 0 < η)
    (hslack : ∀ t ∈ Icc 0 b, tumourVolume (x t) + η ≤ P.Vc)
    {p₁ p₂ : ℝ → ℝ × ℝ} (hp₁ : ContinuousOn p₁ (Icc 0 b)) (hp₂ : ContinuousOn p₂ (Icc 0 b))
    (hp₁Eq : ∀ t ∈ Icc 0 b, p₁ t = p₁ 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p₁ s))
    (hp₂Eq : ∀ t ∈ Icc 0 b, p₂ t = p₂ 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p₂ s))
    (hp₁b : p₁ b = (1, 0)) (hp₂b : p₂ b = (0, 1))
    {lam : Fin 4 → ℝ} (hlam0 : lam 0 = 1) (hlamS : ∀ j : Fin 4, j ≠ 0 → lam j = 0)
    {φ : Fin 4 → ℝ → ℝ} (hφ0 : φ 0 = u) (hφm : ∀ j, Measurable (φ j))
    (hφS : ∀ j : Fin 4, j ≠ 0 → ∀ s, -u s ≤ φ j s ∧ φ j s ≤ P.M - u s)
    {cstar : Fin 4 → ℝ} (hc0 : 1 < cstar 0) (hcS : ∀ j : Fin 4, j ≠ 0 → 1 ≤ cstar j)
    (hcenter : variationVec P x lam φ p₁ p₂ b cstar = 0)
    (hsurj : ∀ w, ∃ c, variationVec P x lam φ p₁ p₂ b c = w) : False := by
  obtain ⟨Kf, Bf, hKf, hBf0, hL, hB⟩ := drift_box_constants P
  have hu := hopt.admissible
  have hx := hopt.trajectory
  have hM := P.M_pos
  have huM : ∀ s, |u s| ≤ P.M := fun s =>
    abs_le.mpr ⟨by linarith [(hu.mem_Icc s).1], (hu.mem_Icc s).2⟩
  have hlam : ∀ j, |lam j| ≤ 1 := by
    intro j
    by_cases hj : j = 0
    · simp [hj, hlam0]
    · simp [hlamS j hj]
  have hφ : ∀ j s, |φ j s| ≤ P.M := by
    intro j s
    by_cases hj : j = 0
    · rw [hj, hφ0]
      exact huM s
    · have h₁ := hφS j hj s
      have h₂ := hu.mem_Icc s
      exact abs_le.mpr ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
  -- The reference trajectory stays in the simplex.
  have hx0S : x 0 ∈ simplex := by
    rw [hopt.init]
    exact ⟨hx₀.1, hx₀.2.1, hx₀.2.2.trans (by linarith [P.Vc_lt, P.ε_nonneg])⟩
  have hxS : ∀ s ∈ Icc 0 b, x s ∈ simplex := fun s hs => hx.mem_simplex hu hx0S hs.1
  have hxB : ∀ s ∈ Icc 0 b, x s ∈ boxSet := fun s hs =>
    mem_box_of_near_simplex (hxS s hs) (by simp)
  have hxc : ContinuousOn x (Icc 0 b) := hx.continuousOn.mono Icc_subset_Ici_self
  have hxcu : ContinuousOn x (uIcc 0 b) := by rwa [uIcc_of_le hb.le]
  have hp₁u : ContinuousOn p₁ (uIcc 0 b) := by rwa [uIcc_of_le hb.le]
  have hp₂u : ContinuousOn p₂ (uIcc 0 b) := by rwa [uIcc_of_le hb.le]
  -- A common bound for the two adjoints.
  obtain ⟨Pb₁, hPb₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hp₁
  obtain ⟨Pb₂, hPb₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hp₂
  obtain ⟨Pb, hPb0, hPb₁', hPb₂'⟩ : ∃ Pb : ℝ, 0 ≤ Pb ∧ (∀ s ∈ Icc 0 b, ‖p₁ s‖ ≤ Pb) ∧
      ∀ s ∈ Icc 0 b, ‖p₂ s‖ ≤ Pb :=
    ⟨max (max Pb₁ Pb₂) 0, le_max_right _ _,
      fun s hs => (hPb₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun s hs => (hPb₂ s hs).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  -- Solutions of the rescaled, perturbed state equation.
  have hex : ∀ a : Fin 4 → ℝ, ∃ y : ℝ → ℝ × ℝ, ContinuousOn y (Icc 0 b) ∧
      ∀ t ∈ Icc 0 b, y t = x₀ + ∫ s in (0 : ℝ)..t, sRate P (famL lam a) (famM u φ a s) (y s) :=
    fun a => exists_sRate_solution hKf hL hB hb.le x₀ _ (measurable_famM hu.measurable hφm a)
      (abs_famM_le huM hφ a)
  choose Y hYc hYeq using hex
  have hY0 : ∀ a, Y a 0 = x₀ := fun a => by simpa using hYeq a 0 ⟨le_rfl, hb.le⟩
  have hYeq' : ∀ a, ∀ t ∈ Icc 0 b,
      Y a t = Y a 0 + ∫ s in (0 : ℝ)..t, sRate P (famL lam a) (famM u φ a s) (Y a s) := by
    intro a t ht
    rw [hY0]
    exact hYeq a t ht
  have hxEq : ∀ t ∈ Icc 0 b,
      x t = x 0 + ∫ s in (0 : ℝ)..t, sRate P (famL lam 0) (famM u φ 0 s) (x s) := by
    rw [famL_zero, famM_zero]
    exact traj_eq_sRate hu hx hxB
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁, C₁ = famC P Kf Bf b := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := hC₁def ▸ famC_nonneg P hBf0 hb.le
  have hdist : ∀ a a' : Fin 4 → ℝ, ‖a'‖ ≤ 1 → ∀ t ∈ Icc 0 b,
      ‖Y a t - Y a' t‖ ≤ C₁ * ‖a - a'‖ := fun a a' ha' => hC₁def ▸
    fam_sol_dist_le hKf hBf0 hL hB hu hlam hφm hφ hb.le ha' (hYc a) (hYc a') (hYeq' a)
      (hYeq' a') (by rw [hY0, hY0])
  have hdistx : ∀ a, ∀ t ∈ Icc 0 b, ‖Y a t - x t‖ ≤ C₁ * ‖a‖ := by
    intro a t ht
    have h := fam_sol_dist_le hKf hBf0 hL hB hu hlam hφm hφ hb.le (a := a) (a' := 0)
      (by simp) (hYc a) hxc (hYeq' a) hxEq (by rw [hY0, hopt.init]) t ht
    rw [sub_zero, ← hC₁def] at h
    exact h
  have hE0 : Y 0 b = x b := by
    have h := hdistx 0 b ⟨hb.le, le_rfl⟩
    rw [norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  -- The linearization of the endpoint map.
  let Vlin : (Fin 4 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := variationVec P x lam φ p₁ p₂ b
      map_add' := variationVec_add hφm hφ hxcu hp₁u hp₂u
      map_smul' := fun r c => variationVec_smul P x p₁ p₂ lam φ b r c }
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap Vlin
  have hLapp : ∀ c, L c = variationVec P x lam φ p₁ p₂ b c := fun c => by
    simp only [L, Vlin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂, C₂ =
      b * (2 * Pb * (8 * Kf * C₁ + 4 * C₁ * C₁ + 8 * P.M * (P.α + P.d) * C₁)) := ⟨_, rfl⟩
  have hαd : 0 ≤ P.α + P.d := by linarith [P.α_nonneg, P.d_pos]
  have hC₂ : 0 ≤ C₂ := by rw [hC₂def]; positivity
  -- One component of the approximation estimate.
  have hcomp : ∀ R : ℝ, R ≤ 1 → C₁ * R ≤ 1 / 2 → ∀ a a' : Fin 4 → ℝ, ‖a‖ ≤ R → ‖a'‖ ≤ R →
      ∀ p : ℝ → ℝ × ℝ, ContinuousOn p (Icc 0 b) →
      (∀ t ∈ Icc 0 b, p t = p 0 + ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p s)) →
      (∀ s ∈ Icc 0 b, ‖p s‖ ≤ Pb) →
      |statePairing (p b) (Y a b - Y a' b) - ∫ s in (0 : ℝ)..b,
        statePairing (p s) (variationField P x lam φ (a - a') s)| ≤ C₂ * R * ‖a - a'‖ := by
    intro R hR1 hRbox a a' ha ha' p hp hpEq hPb
    have ha1 : ‖a‖ ≤ 1 := ha.trans hR1
    have ha'1 : ‖a'‖ ≤ 1 := ha'.trans hR1
    have hnear : ∀ a₂ : Fin 4 → ℝ, ‖a₂‖ ≤ R → ∀ s ∈ Icc 0 b, ‖Y a₂ s - x s‖ ≤ C₁ * R :=
      fun a₂ ha₂ s hs => (hdistx a₂ s hs).trans (mul_le_mul_of_nonneg_left ha₂ hC₁)
    have hbox : ∀ a₂ : Fin 4 → ℝ, ‖a₂‖ ≤ R → ∀ s ∈ Icc 0 b, Y a₂ s ∈ boxSet :=
      fun a₂ ha₂ s hs => mem_box_of_near_simplex (hxS s hs) ((hnear a₂ ha₂ s hs).trans hRbox)
    have hmB : ∀ a₂ : Fin 4 → ℝ, ‖a₂‖ ≤ 1 → ∀ s, |famM u φ a₂ s| ≤ P.M + 4 * P.M := by
      intro a₂ ha₂ s
      have h₁ := abs_famM_le huM hφ a₂ s
      have h₂ := mul_le_mul_of_nonneg_right ha₂ hM.le
      linarith
    have hr₂ : |famL lam a' - 1| ≤ 4 * R := by
      have h := abs_famL_sub_le hlam a' 0
      rw [famL_zero, sub_zero] at h
      linarith
    have hr₃ : ∀ s, |famM u φ a' s - u s| ≤ 4 * (R * P.M) := by
      intro s
      have h := abs_famM_sub_le (u := u) hφ a' 0 s
      rw [famM_zero, sub_zero] at h
      have h₂ := mul_le_mul_of_nonneg_right ha' hM.le
      linarith
    have h := pair_approx hKf hL hu hb.le hxc hp hpEq (measurable_famM hu.measurable hφm a)
      (measurable_famM hu.measurable hφm a') (hmB a ha1) (hmB a' ha'1) (hYc a) (hYc a')
      (hYeq' a) (hYeq' a') (by rw [hY0, hY0]) hxB (hbox a ha) (hbox a' ha') hPb
      (hnear a ha) (hnear a' ha') (hdist a a' ha'1) (abs_famL_sub_le hlam a a') hr₂
      (abs_famM_sub_le hφ a a') hr₃
    have hfield : ∀ s, variationField P x lam φ (a - a') s =
        (famL lam a - famL lam a') • drift P (x s) +
          (famM u φ a s - famM u φ a' s) • doseField P (x s) := fun s => by
      rw [famL_sub, famM_sub]
      rfl
    simp only [hfield]
    refine h.trans (le_of_eq ?_)
    rw [hC₂def]
    ring
  -- Choice of the scale.
  have hsurjL : Function.Surjective L := fun w => by
    obtain ⟨c, hc⟩ := hsurj w
    exact ⟨c, (hLapp c).trans hc⟩
  let Linv := ContinuousLinearMap.nonlinearRightInverseOfSurjective L
    (LinearMap.range_eq_top.mpr hsurjL)
  have hKpos : 0 < (Linv.nnNorm : ℝ) :=
    ContinuousLinearMap.nonlinearRightInverseOfSurjective_nnNorm_pos L _
  have hN : 1 ≤ ‖cstar‖ + 1 := by linarith [norm_nonneg cstar]
  obtain ⟨R, hR0, hR3, hRbox, hRη, hRK⟩ :=
    scale_choice hC₁ hC₂ hη (inv_pos.mpr hKpos) hN
  -- The endpoint map approximates its linearization on the ball of radius `R`.
  let E : (Fin 4 → ℝ) → ℝ × ℝ := fun a => Y a b
  let c : ℝ≥0 := ⟨C₂ * R, mul_nonneg hC₂ hR0.le⟩
  have hR1 : R ≤ 1 := hR3.trans (by norm_num)
  have hApprox : ApproximatesLinearOn E L (Metric.closedBall 0 R) c := by
    intro a ha a' ha'
    rw [mem_closedBall_zero_iff] at ha ha'
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · have h := hcomp R hR1 hRbox a a' ha ha' p₁ hp₁ hp₁Eq hPb₁'
      have e₁ : statePairing (p₁ b) (Y a b - Y a' b) = (Y a b - Y a' b).1 := by
        rw [hp₁b]
        simp [statePairing]
      rw [e₁] at h
      rw [Real.norm_eq_abs, Prod.fst_sub, hLapp]
      exact h
    · have h := hcomp R hR1 hRbox a a' ha ha' p₂ hp₂ hp₂Eq hPb₂'
      have e₂ : statePairing (p₂ b) (Y a b - Y a' b) = (Y a b - Y a' b).2 := by
        rw [hp₂b]
        simp [statePairing]
      rw [e₂] at h
      rw [Real.norm_eq_abs, Prod.snd_sub, hLapp]
      exact h
  -- A preimage of the reference endpoint near the positive centre.
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = R / (‖cstar‖ + 1) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; exact div_pos hR0 (by linarith)
  have hρR : ρ * (‖cstar‖ + 1) = R := by
    rw [hρdef]
    field_simp
  have hastar_norm : ‖ρ • cstar‖ = ρ * ‖cstar‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
  have hball : Metric.closedBall (ρ • cstar) ρ ⊆ Metric.closedBall 0 R := by
    intro a ha
    rw [mem_closedBall_zero_iff]
    rw [Metric.mem_closedBall, dist_eq_norm] at ha
    calc ‖a‖ = ‖(a - ρ • cstar) + ρ • cstar‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - ρ • cstar‖ + ‖ρ • cstar‖ := norm_add_le _ _
      _ ≤ R := by rw [hastar_norm]; linarith
  have hsurjOn := hApprox.surjOn_closedBall_of_nonlinearRightInverse Linv hρ0.le hball
  have hLastar : L (ρ • cstar) = 0 := by
    rw [hLapp]
    exact (variationVec_smul P x p₁ p₂ lam φ b ρ cstar).trans (by rw [hcenter, smul_zero])
  have htarget : x b ∈ Metric.closedBall (E (ρ • cstar))
      (((Linv.nnNorm : ℝ)⁻¹ - c) * ρ) := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    have h := hApprox (ρ • cstar) (hball (Metric.mem_closedBall_self hρ0.le)) 0
      (Metric.mem_closedBall_self hR0.le)
    rw [sub_zero, hLastar, sub_zero] at h
    change ‖Y (ρ • cstar) b - Y 0 b‖ ≤ (C₂ * R) * ‖ρ • cstar‖ at h
    rw [hE0, hastar_norm] at h
    refine h.trans ?_
    change C₂ * R * (ρ * ‖cstar‖) ≤ ((Linv.nnNorm : ℝ)⁻¹ - C₂ * R) * ρ
    have k := mul_le_mul_of_nonneg_right hRK hρ0.le
    have k' : 0 ≤ C₂ * R * ρ := mul_nonneg (mul_nonneg hC₂ hR0.le) hρ0.le
    nlinarith
  obtain ⟨a, ha, hEa⟩ := hsurjOn htarget
  have haR : ‖a‖ ≤ R := mem_closedBall_zero_iff.mp (hball ha)
  rw [Metric.mem_closedBall, dist_eq_norm] at ha
  have hcoord : ∀ j, ρ * cstar j - ρ ≤ a j := by
    intro j
    have h := (norm_le_pi_norm (a - ρ • cstar) j).trans ha
    rw [Pi.sub_apply, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul] at h
    linarith [(abs_le.mp h).1]
  have ha0 : 0 < a 0 := by
    have h₁ := hcoord 0
    have h₂ : 0 < ρ * (cstar 0 - 1) := mul_pos hρ0 (by linarith)
    linarith
  have haS : ∀ j : Fin 4, j ≠ 0 → 0 ≤ a j := by
    intro j hj
    have h₁ := hcoord j
    have h₂ : 0 ≤ ρ * (cstar j - 1) := mul_nonneg hρ0.le (by linarith [hcS j hj])
    linarith
  have haj : ∀ j, a j ≤ R := fun j => by
    have h := norm_le_pi_norm a j
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans haR)
  have hsum : a 1 + a 2 + a 3 ≤ 1 + a 0 := by
    linarith [haj 1, haj 2, haj 3]
  have hnearA : ∀ s ∈ Icc 0 b, ‖Y a s - x s‖ ≤ C₁ * R := fun s hs =>
    (hdistx a s hs).trans (mul_le_mul_of_nonneg_left haR hC₁)
  refine rescaled_competitor_contra hopt hb hbT hlam0 hlamS hφ0 hφm hφS ha0 haS hsum (hYc a)
    (hYeq a) (fun s hs => mem_box_of_near_simplex (hxS s hs) ((hnearA s hs).trans hRbox))
    (fun s hs => ?_) hEa
  have h₁ := tumourVolume_le_add_norm (Y a s) (x s)
  have h₂ := hnearA s hs
  have h₃ := hslack s hs
  linarith

/-! ### Separation of the variational cone -/

private noncomputable def switchVec (P : Params) (x p₁ p₂ : ℝ → ℝ × ℝ) (b : ℝ) (h : ℝ → ℝ) :
    ℝ × ℝ :=
  (∫ s in (0 : ℝ)..b, h s * switchingFunction P (p₁ s) (x s),
    ∫ s in (0 : ℝ)..b, h s * switchingFunction P (p₂ s) (x s))

private noncomputable def energyVec (P : Params) (u : ℝ → ℝ) (x p₁ p₂ : ℝ → ℝ × ℝ) (b : ℝ) :
    ℝ × ℝ :=
  (∫ s in (0 : ℝ)..b, hamiltonian P 0 (p₁ s) (x s) (u s),
    ∫ s in (0 : ℝ)..b, hamiltonian P 0 (p₂ s) (x s) (u s))

private def coneSet (P : Params) (u : ℝ → ℝ) (x p₁ p₂ : ℝ → ℝ × ℝ) (b : ℝ) : Set (ℝ × ℝ) :=
  {k | ∃ t : ℝ, 0 ≤ t ∧ ∃ h : ℝ → ℝ, Measurable h ∧
    (∀ s, -(t * u s) ≤ h s ∧ h s ≤ t * (P.M - u s)) ∧ k = switchVec P x p₁ p₂ b h}

private theorem continuousOn_switchingFunction {P : Params} {x p : ℝ → ℝ × ℝ} {b : ℝ}
    (hx : ContinuousOn x (uIcc 0 b)) (hp : ContinuousOn p (uIcc 0 b)) :
    ContinuousOn (fun s => switchingFunction P (p s) (x s)) (uIcc 0 b) := by
  unfold switchingFunction doseField
  fun_prop

private theorem intervalIntegrable_mul_switching {P : Params} {x p : ℝ → ℝ × ℝ} {b : ℝ}
    (hx : ContinuousOn x (uIcc 0 b)) (hp : ContinuousOn p (uIcc 0 b)) {h : ℝ → ℝ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ s, |h s| ≤ B) :
    IntervalIntegrable (fun s => h s * switchingFunction P (p s) (x s)) volume 0 b :=
  (intervalIntegrable_of_abs_le hh hB 0 b).mul_continuousOn
    (continuousOn_switchingFunction hx hp)

private theorem intervalIntegrable_hamiltonian {P : Params} {u : ℝ → ℝ} (hu : IsAdmissible P u)
    {x p : ℝ → ℝ × ℝ} {b : ℝ} (hx : ContinuousOn x (uIcc 0 b)) (hp : ContinuousOn p (uIcc 0 b)) :
    IntervalIntegrable (fun s => hamiltonian P 0 (p s) (x s) (u s)) volume 0 b := by
  have hc : ContinuousOn (fun s => -(0 : ℝ) + ((p s).1 * (drift P (x s)).1 +
      (p s).2 * (drift P (x s)).2)) (uIcc 0 b) := by
    unfold drift
    fun_prop
  have huB : ∀ s, |u s| ≤ P.M := fun s =>
    abs_le.mpr ⟨by linarith [(hu.mem_Icc s).1, P.M_pos], (hu.mem_Icc s).2⟩
  exact hc.intervalIntegrable.add
    (intervalIntegrable_mul_switching hx hp hu.measurable huB)

private theorem switchVec_lincomb {P : Params} {x p₁ p₂ : ℝ → ℝ × ℝ} {b : ℝ}
    (hx : ContinuousOn x (uIcc 0 b)) (hp₁ : ContinuousOn p₁ (uIcc 0 b))
    (hp₂ : ContinuousOn p₂ (uIcc 0 b)) {h h' : ℝ → ℝ} (hh : Measurable h)
    (hh' : Measurable h') {B : ℝ} (hB : ∀ s, |h s| ≤ B) (hB' : ∀ s, |h' s| ≤ B) (r r' : ℝ) :
    switchVec P x p₁ p₂ b (fun s => r * h s + r' * h' s) =
      r • switchVec P x p₁ p₂ b h + r' • switchVec P x p₁ p₂ b h' := by
  have e : ∀ p : ℝ → ℝ × ℝ, ContinuousOn p (uIcc 0 b) →
      (∫ s in (0 : ℝ)..b, (r * h s + r' * h' s) * switchingFunction P (p s) (x s)) =
        r * (∫ s in (0 : ℝ)..b, h s * switchingFunction P (p s) (x s)) +
          r' * ∫ s in (0 : ℝ)..b, h' s * switchingFunction P (p s) (x s) := by
    intro p hp
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        ((intervalIntegrable_mul_switching hx hp hh hB).const_mul r)
        ((intervalIntegrable_mul_switching hx hp hh' hB').const_mul r')]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  simp only [switchVec, e p₁ hp₁, e p₂ hp₂, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

private theorem abs_le_of_cone {P : Params} {u : ℝ → ℝ} (hu : IsAdmissible P u) {t : ℝ}
    (ht : 0 ≤ t) {h : ℝ → ℝ} (hh : ∀ s, -(t * u s) ≤ h s ∧ h s ≤ t * (P.M - u s)) (s : ℝ) :
    |h s| ≤ t * P.M := by
  have h₁ := mul_le_mul_of_nonneg_left (hu.mem_Icc s).2 ht
  have h₂ := mul_nonneg ht (hu.mem_Icc s).1
  exact abs_le.mpr ⟨by linarith [(hh s).1], by linarith [(hh s).2]⟩

private theorem convex_coneSet {P : Params} {u : ℝ → ℝ} (hu : IsAdmissible P u)
    {x p₁ p₂ : ℝ → ℝ × ℝ} {b : ℝ} (hx : ContinuousOn x (uIcc 0 b))
    (hp₁ : ContinuousOn p₁ (uIcc 0 b)) (hp₂ : ContinuousOn p₂ (uIcc 0 b)) :
    Convex ℝ (coneSet P u x p₁ p₂ b) := by
  intro k hk k' hk' r r' hr hr' _
  obtain ⟨t, ht, h, hh, hhb, rfl⟩ := hk
  obtain ⟨t', ht', h', hh', hh'b, rfl⟩ := hk'
  refine ⟨r * t + r' * t', by positivity, fun s => r * h s + r' * h' s,
    (hh.const_mul r).add (hh'.const_mul r'), fun s => ⟨?_, ?_⟩, ?_⟩
  · have k₁ := mul_le_mul_of_nonneg_left (hhb s).1 hr
    have k₂ := mul_le_mul_of_nonneg_left (hh'b s).1 hr'
    linarith
  · have k₁ := mul_le_mul_of_nonneg_left (hhb s).2 hr
    have k₂ := mul_le_mul_of_nonneg_left (hh'b s).2 hr'
    linarith
  · have hM := P.M_pos
    refine (switchVec_lincomb hx hp₁ hp₂ hh hh' (B := (t + t') * P.M) (fun s => ?_)
      (fun s => ?_) r r').symm
    · have := abs_le_of_cone hu ht hhb s
      nlinarith
    · have := abs_le_of_cone hu ht' hh'b s
      nlinarith

private theorem zero_mem_coneSet (P : Params) (u : ℝ → ℝ) (x p₁ p₂ : ℝ → ℝ × ℝ) (b : ℝ) :
    (0 : ℝ × ℝ) ∈ coneSet P u x p₁ p₂ b :=
  ⟨0, le_rfl, fun _ => 0, measurable_const, fun s => ⟨by simp, by simp⟩,
    by ext <;> simp [switchVec]⟩

private theorem smul_mem_coneSet {P : Params} {u : ℝ → ℝ} (hu : IsAdmissible P u)
    {x p₁ p₂ : ℝ → ℝ × ℝ} {b : ℝ} (hx : ContinuousOn x (uIcc 0 b))
    (hp₁ : ContinuousOn p₁ (uIcc 0 b)) (hp₂ : ContinuousOn p₂ (uIcc 0 b)) (r : ℝ) (hr : 0 ≤ r)
    (k : ℝ × ℝ) (hk : k ∈ coneSet P u x p₁ p₂ b) : r • k ∈ coneSet P u x p₁ p₂ b := by
  obtain ⟨t, ht, h, hh, hhb, rfl⟩ := hk
  refine ⟨r * t, mul_nonneg hr ht, fun s => r * h s + 0 * h s,
    (hh.const_mul r).add (hh.const_mul 0), fun s => ⟨?_, ?_⟩, ?_⟩
  · have k₁ := mul_le_mul_of_nonneg_left (hhb s).1 hr
    linarith
  · have k₁ := mul_le_mul_of_nonneg_left (hhb s).2 hr
    linarith
  · rw [switchVec_lincomb hx hp₁ hp₂ hh hh (abs_le_of_cone hu ht hhb)
      (abs_le_of_cone hu ht hhb) r 0, zero_smul, add_zero]

private theorem pairing_variationField_eq (P : Params) (u φ₁ φ₂ φ₃ : ℝ → ℝ)
    (x p : ℝ → ℝ × ℝ) (c : Fin 4 → ℝ) (s : ℝ) :
    statePairing (p s) (variationField P x ![1, 0, 0, 0] ![u, φ₁, φ₂, φ₃] c s) =
      c 0 * hamiltonian P 0 (p s) (x s) (u s) +
        c 1 * (φ₁ s * switchingFunction P (p s) (x s)) +
        c 2 * (φ₂ s * switchingFunction P (p s) (x s)) +
        c 3 * (φ₃ s * switchingFunction P (p s) (x s)) := by
  simp [variationField, Fin.sum_univ_four, statePairing, hamiltonian, switchingFunction]
  ring

private theorem variationVec_eq {P : Params} {u : ℝ → ℝ} (hu : IsAdmissible P u)
    {x p₁ p₂ : ℝ → ℝ × ℝ} {b : ℝ} (hx : ContinuousOn x (uIcc 0 b))
    (hp₁ : ContinuousOn p₁ (uIcc 0 b)) (hp₂ : ContinuousOn p₂ (uIcc 0 b))
    {φ₁ φ₂ φ₃ : ℝ → ℝ} (hm₁ : Measurable φ₁) (hm₂ : Measurable φ₂) (hm₃ : Measurable φ₃)
    {B : ℝ} (hB₁ : ∀ s, |φ₁ s| ≤ B) (hB₂ : ∀ s, |φ₂ s| ≤ B) (hB₃ : ∀ s, |φ₃ s| ≤ B)
    (c : Fin 4 → ℝ) :
    variationVec P x ![1, 0, 0, 0] ![u, φ₁, φ₂, φ₃] p₁ p₂ b c =
      c 0 • energyVec P u x p₁ p₂ b + c 1 • switchVec P x p₁ p₂ b φ₁ +
        c 2 • switchVec P x p₁ p₂ b φ₂ + c 3 • switchVec P x p₁ p₂ b φ₃ := by
  have e : ∀ p : ℝ → ℝ × ℝ, ContinuousOn p (uIcc 0 b) →
      (∫ s in (0 : ℝ)..b,
        statePairing (p s) (variationField P x ![1, 0, 0, 0] ![u, φ₁, φ₂, φ₃] c s)) =
        c 0 * (∫ s in (0 : ℝ)..b, hamiltonian P 0 (p s) (x s) (u s)) +
          c 1 * (∫ s in (0 : ℝ)..b, φ₁ s * switchingFunction P (p s) (x s)) +
          c 2 * (∫ s in (0 : ℝ)..b, φ₂ s * switchingFunction P (p s) (x s)) +
          c 3 * (∫ s in (0 : ℝ)..b, φ₃ s * switchingFunction P (p s) (x s)) := by
    intro p hp
    simp only [pairing_variationField_eq]
    have I₀ := (intervalIntegrable_hamiltonian hu hx hp).const_mul (c 0)
    have I₁ := (intervalIntegrable_mul_switching (P := P) hx hp hm₁ hB₁).const_mul (c 1)
    have I₂ := (intervalIntegrable_mul_switching (P := P) hx hp hm₂ hB₂).const_mul (c 2)
    have I₃ := (intervalIntegrable_mul_switching (P := P) hx hp hm₃ hB₃).const_mul (c 3)
    rw [intervalIntegral.integral_add ((I₀.add I₁).add I₂) I₃,
      intervalIntegral.integral_add (I₀.add I₁) I₂, intervalIntegral.integral_add I₀ I₁,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [variationVec, e p₁ hp₁, e p₂ hp₂, energyVec, switchVec, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul]

private theorem switchVec_div {P : Params} {x p₁ p₂ : ℝ → ℝ × ℝ} {b : ℝ}
    (hx : ContinuousOn x (uIcc 0 b)) (hp₁ : ContinuousOn p₁ (uIcc 0 b))
    (hp₂ : ContinuousOn p₂ (uIcc 0 b)) {h : ℝ → ℝ} (hh : Measurable h) {B : ℝ}
    (hB : ∀ s, |h s| ≤ B) (T' : ℝ) :
    switchVec P x p₁ p₂ b (fun s => h s / T') = T'⁻¹ • switchVec P x p₁ p₂ b h := by
  have h' := switchVec_lincomb (P := P) hx hp₁ hp₂ hh hh hB hB T'⁻¹ 0
  simp only [zero_mul, add_zero, zero_smul] at h'
  rw [← h']
  simp only [div_eq_inv_mul]

private theorem exists_separating_covector {P : Params} {x₀ : ℝ × ℝ} {u : ℝ → ℝ}
    {x : ℝ → ℝ × ℝ} {T b η : ℝ} (hopt : IsTimeOptimal P x₀ u x T)
    (hx₀ : x₀ ∈ preFailureRegion P) (hb : 0 < b) (hbT : b ≤ T) (hη : 0 < η)
    (hslack : ∀ t ∈ Icc 0 b, tumourVolume (x t) + η ≤ P.Vc)
    {p₁ p₂ : ℝ → ℝ × ℝ} (hp₁ : ContinuousOn p₁ (Icc 0 b)) (hp₂ : ContinuousOn p₂ (Icc 0 b))
    (hp₁Eq : ∀ t ∈ Icc 0 b, p₁ t = p₁ 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p₁ s))
    (hp₂Eq : ∀ t ∈ Icc 0 b, p₂ t = p₂ 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p₂ s))
    (hp₁b : p₁ b = (1, 0)) (hp₂b : p₂ b = (0, 1)) :
    ∃ q : ℝ × ℝ, q ≠ 0 ∧
      (∀ v : ℝ → ℝ, IsAdmissible P v →
        0 ≤ statePairing q (switchVec P x p₁ p₂ b (fun s => v s - u s))) ∧
      0 ≤ statePairing q (energyVec P u x p₁ p₂ b) := by
  have hu := hopt.admissible
  have hM := P.M_pos
  have hxc : ContinuousOn x (uIcc 0 b) := by
    rw [uIcc_of_le hb.le]
    exact hopt.trajectory.continuousOn.mono Icc_subset_Ici_self
  have hp₁u : ContinuousOn p₁ (uIcc 0 b) := by rwa [uIcc_of_le hb.le]
  have hp₂u : ContinuousOn p₂ (uIcc 0 b) := by rwa [uIcc_of_le hb.le]
  set kE := energyVec P u x p₁ p₂ b with hkE
  by_cases hint : -kE ∈ interior (coneSet P u x p₁ p₂ b)
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    have hδ : 0 < ε / 2 := by positivity
    have hmem : ∀ w : ℝ × ℝ, ‖w‖ ≤ ε / 2 → -kE + w ∈ coneSet P u x p₁ p₂ b := by
      intro w hw
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith
    have hδne : ε / 2 ≠ 0 := hδ.ne'
    have hn₁ : ‖((ε / 2, 0) : ℝ × ℝ)‖ ≤ ε / 2 := by
      simp [abs_of_pos hε, hδ.le]
    have hn₂ : ‖((0, ε / 2) : ℝ × ℝ)‖ ≤ ε / 2 := by
      simp [abs_of_pos hε, hδ.le]
    have hn₃ : ‖((-(ε / 2), -(ε / 2)) : ℝ × ℝ)‖ ≤ ε / 2 := by
      simp [abs_of_pos hε]
    obtain ⟨t₁, ht₁, h₁, hm₁, hb₁, e₁⟩ := hmem _ hn₁
    obtain ⟨t₂, ht₂, h₂, hm₂, hb₂, e₂⟩ := hmem _ hn₂
    obtain ⟨t₃, ht₃, h₃, hm₃, hb₃, e₃⟩ := hmem _ hn₃
    obtain ⟨T', hT'def⟩ : ∃ T', T' = t₁ + t₂ + t₃ + 1 := ⟨_, rfl⟩
    have hT' : 1 ≤ T' := by linarith
    have hT'0 : 0 < T' := by linarith
    have hT'ne : T' ≠ 0 := hT'0.ne'
    have hdiv : ∀ {t : ℝ} {h : ℝ → ℝ}, 0 ≤ t → t ≤ T' →
        (∀ s, -(t * u s) ≤ h s ∧ h s ≤ t * (P.M - u s)) →
        ∀ s, -u s ≤ h s / T' ∧ h s / T' ≤ P.M - u s := by
      intro t h _ htT hh s
      have hu0 := (hu.mem_Icc s).1
      have hu1 := (hu.mem_Icc s).2
      have k₁ := mul_le_mul_of_nonneg_right htT hu0
      have k₂ := mul_le_mul_of_nonneg_right htT (by linarith : 0 ≤ P.M - u s)
      constructor
      · rw [le_div_iff₀ hT'0]
        linarith [(hh s).1]
      · rw [div_le_iff₀ hT'0]
        linarith [(hh s).2]
    have hS₁ := hdiv ht₁ (by linarith) hb₁
    have hS₂ := hdiv ht₂ (by linarith) hb₂
    have hS₃ := hdiv ht₃ (by linarith) hb₃
    have hMB : ∀ {h : ℝ → ℝ}, (∀ s, -u s ≤ h s ∧ h s ≤ P.M - u s) → ∀ s, |h s| ≤ P.M :=
      fun hh s => abs_le.mpr ⟨by linarith [(hh s).1, (hu.mem_Icc s).2],
        by linarith [(hh s).2, (hu.mem_Icc s).1]⟩
    have hsw₁ : switchVec P x p₁ p₂ b (fun s => h₁ s / T') = T'⁻¹ • (-kE + (ε / 2, 0)) := by
      rw [e₁]
      exact switchVec_div hxc hp₁u hp₂u hm₁ (abs_le_of_cone hu ht₁ hb₁) T'
    have hsw₂ : switchVec P x p₁ p₂ b (fun s => h₂ s / T') = T'⁻¹ • (-kE + (0, ε / 2)) := by
      rw [e₂]
      exact switchVec_div hxc hp₁u hp₂u hm₂ (abs_le_of_cone hu ht₂ hb₂) T'
    have hsw₃ : switchVec P x p₁ p₂ b (fun s => h₃ s / T') =
        T'⁻¹ • (-kE + (-(ε / 2), -(ε / 2))) := by
      rw [e₃]
      exact switchVec_div hxc hp₁u hp₂u hm₃ (abs_le_of_cone hu ht₃ hb₃) T'
    have hvv := variationVec_eq hu hxc hp₁u hp₂u (hm₁.div_const T') (hm₂.div_const T')
      (hm₃.div_const T') (hMB hS₁) (hMB hS₂) (hMB hS₃)
    refine no_rescaled_gain hopt hx₀ hb hbT hη hslack hp₁ hp₂ hp₁Eq hp₂Eq hp₁b hp₂b
      (lam := ![1, 0, 0, 0])
      (φ := ![u, fun s => h₁ s / T', fun s => h₂ s / T', fun s => h₃ s / T'])
      (cstar := ![3, T', T', T']) rfl ?_ rfl ?_ ?_ (by norm_num) ?_ ?_ ?_
    · intro j hj
      fin_cases j <;> simp_all
    · intro j
      fin_cases j
      exacts [hu.measurable, hm₁.div_const _, hm₂.div_const _, hm₃.div_const _]
    · intro j hj
      fin_cases j
      exacts [absurd rfl hj, hS₁, hS₂, hS₃]
    · intro j hj
      fin_cases j
      exacts [absurd rfl hj, hT', hT', hT']
    · rw [hvv, hsw₁, hsw₂, hsw₃]
      ext <;> simp <;> field_simp <;> ring
    · intro w
      refine ⟨![0, T' * ((2 * w.1 - w.2) / (3 * (ε / 2))),
        T' * ((2 * w.2 - w.1) / (3 * (ε / 2))),
        -(T' * ((2 * w.1 - w.2) / (3 * (ε / 2)) + (2 * w.2 - w.1) / (3 * (ε / 2))))], ?_⟩
      rw [hvv, hsw₁, hsw₂, hsw₃]
      ext <;> simp <;> field_simp <;> ring
  · obtain ⟨q, hq, hqC, hqd⟩ := separates_endpoint_cone (convex_coneSet hu hxc hp₁u hp₂u)
      (zero_mem_coneSet P u x p₁ p₂ b) (smul_mem_coneSet hu hxc hp₁u hp₂u) hint
    refine ⟨q, hq, fun v hv => hqC _ ⟨1, zero_le_one, fun s => v s - u s,
      hv.measurable.sub hu.measurable, fun s => ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · linarith [(hv.mem_Icc s).1]
    · linarith [(hv.mem_Icc s).2]
    · have : statePairing q (-kE) = -statePairing q kE := by
        simp only [statePairing, Prod.fst_neg, Prod.snd_neg]
        ring
      linarith

/-! ### The extremal lift -/

private theorem adjointRate_lincomb (P : Params) (x : ℝ × ℝ) (v a a' : ℝ) (p p' : ℝ × ℝ) :
    adjointRate P x v (a • p + a' • p') =
      a • adjointRate P x v p + a' • adjointRate P x v p' := by
  ext <;> simp [adjointRate] <;> ring

private theorem switchingFunction_lincomb (P : Params) (x : ℝ × ℝ) (a a' : ℝ) (p p' : ℝ × ℝ) :
    switchingFunction P (a • p + a' • p') x =
      a * switchingFunction P p x + a' * switchingFunction P p' x := by
  simp [switchingFunction]
  ring

private theorem hamiltonian_lincomb (P : Params) (x : ℝ × ℝ) (v a a' : ℝ) (p p' : ℝ × ℝ) :
    hamiltonian P 0 (a • p + a' • p') x v =
      a * hamiltonian P 0 p x v + a' * hamiltonian P 0 p' x v := by
  simp [hamiltonian, switchingFunction]
  ring

-- The general form: neither `0 < x₀₁` nor `0 < t₁` is needed before the critical line.
private theorem exists_isExtremalLift_before_contact (P : Params) {x₀ : ℝ × ℝ}
    {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T t₁ δ : ℝ} (hopt : IsTimeOptimal P x₀ u x T)
    (hx₀ : x₀ ∈ preFailureRegion P) (hN : tumourVolume (x t₁) = P.Vc)
    (hbefore : ∀ t ∈ Ico 0 t₁, tumourVolume (x t) < P.Vc) (hδ : 0 < δ) (hδt : δ < t₁) :
    ∃ p₀ p, IsExtremalLift P u x (t₁ - δ) p₀ p := by
  have hb : 0 < t₁ - δ := by linarith
  have hbt : t₁ - δ < t₁ := by linarith
  have hbT : t₁ - δ ≤ T := hbt.le.trans (first_contact_le_failure hopt hN hbefore)
  obtain ⟨η, hη, hslack⟩ :=
    exists_uniform_volume_slack hopt.trajectory.continuousOn hb.le hbt hbefore
  have hu := hopt.admissible
  have hx := hopt.trajectory
  have hxc : ContinuousOn x (Icc 0 (t₁ - δ)) := hx.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨p₁, hp₁c, hp₁b, hp₁Eq⟩ := exists_adjoint_with_terminal_value hb.le hu hxc (1, 0)
  obtain ⟨p₂, hp₂c, hp₂b, hp₂Eq⟩ := exists_adjoint_with_terminal_value hb.le hu hxc (0, 1)
  obtain ⟨q, hq, hqvar, hqen⟩ := exists_separating_covector hopt hx₀ hb hbT hη hslack hp₁c hp₂c
    hp₁Eq hp₂Eq hp₁b hp₂b
  set b := t₁ - δ with hbdef
  have hxu : ContinuousOn x (uIcc 0 b) := by rwa [uIcc_of_le hb.le]
  have hp₁u : ContinuousOn p₁ (uIcc 0 b) := by rwa [uIcc_of_le hb.le]
  have hp₂u : ContinuousOn p₂ (uIcc 0 b) := by rwa [uIcc_of_le hb.le]
  let p : ℝ → ℝ × ℝ := fun s => q.1 • p₁ s + q.2 • p₂ s
  have hpc : ContinuousOn p (Icc 0 b) := (hp₁c.const_smul q.1).add (hp₂c.const_smul q.2)
  have hpb : p b = q := by
    simp only [p, hp₁b, hp₂b]
    ext <;> simp
  have hpEq : ∀ t ∈ Icc 0 b, p t = p 0 +
      ∫ s in (0 : ℝ)..t, adjointRate P (x s) (u s) (p s) := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Icc 0 b := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have I₁ : IntervalIntegrable (fun s => q.1 • adjointRate P (x s) (u s) (p₁ s)) volume 0 t :=
      (intervalIntegrable_adjointRate hu (hxc.mono hsub) (hp₁c.mono hsub)).smul q.1
    have I₂ : IntervalIntegrable (fun s => q.2 • adjointRate P (x s) (u s) (p₂ s)) volume 0 t :=
      (intervalIntegrable_adjointRate hu (hxc.mono hsub) (hp₂c.mono hsub)).smul q.2
    simp only [p, adjointRate_lincomb]
    rw [intervalIntegral.integral_add I₁ I₂, intervalIntegral.integral_smul,
      intervalIntegral.integral_smul, hp₁Eq t ht, hp₂Eq t ht]
    simp only [smul_add]
    abel
  have hvar : ∀ v : ℝ → ℝ, IsAdmissible P v →
      0 ≤ ∫ t in (0 : ℝ)..b, (v t - u t) * switchingFunction P (p t) (x t) := by
    intro v hv
    have h := hqvar v hv
    have hvB : ∀ s, |v s - u s| ≤ P.M := fun s => abs_le.mpr
      ⟨by linarith [(hv.mem_Icc s).1, (hu.mem_Icc s).2],
        by linarith [(hv.mem_Icc s).2, (hu.mem_Icc s).1]⟩
    have J₁ : IntervalIntegrable
        (fun t => (v t - u t) * switchingFunction P (p₁ t) (x t)) volume 0 b :=
      intervalIntegrable_mul_switching (P := P) (h := fun s => v s - u s) hxu hp₁u
        (hv.measurable.sub hu.measurable) hvB
    have J₂ : IntervalIntegrable
        (fun t => (v t - u t) * switchingFunction P (p₂ t) (x t)) volume 0 b :=
      intervalIntegrable_mul_switching (P := P) (h := fun s => v s - u s) hxu hp₂u
        (hv.measurable.sub hu.measurable) hvB
    have e : (∫ t in (0 : ℝ)..b, (v t - u t) * switchingFunction P (p t) (x t)) =
        q.1 * (∫ t in (0 : ℝ)..b, (v t - u t) * switchingFunction P (p₁ t) (x t)) +
          q.2 * ∫ t in (0 : ℝ)..b, (v t - u t) * switchingFunction P (p₂ t) (x t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (J₁.const_mul _) (J₂.const_mul _)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [p, switchingFunction_lincomb]
      ring
    rw [e]
    exact h
  have henergy : 0 ≤ ∫ t in (0 : ℝ)..b, hamiltonian P 0 (p t) (x t) (u t) := by
    have J₁ := intervalIntegrable_hamiltonian hu hxu hp₁u
    have J₂ := intervalIntegrable_hamiltonian hu hxu hp₂u
    have e : (∫ t in (0 : ℝ)..b, hamiltonian P 0 (p t) (x t) (u t)) =
        q.1 * (∫ t in (0 : ℝ)..b, hamiltonian P 0 (p₁ t) (x t) (u t)) +
          q.2 * ∫ t in (0 : ℝ)..b, hamiltonian P 0 (p₂ t) (x t) (u t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (J₁.const_mul _) (J₂.const_mul _)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [p, hamiltonian_lincomb]
    rw [e]
    exact hqen
  obtain ⟨p₀, hlift⟩ := exists_lift_of_terminal_adjoint_certificate hb.le hu hx hpc
    (hpb ▸ hq) hpEq hvar hb henergy
  exact ⟨p₀, p, hlift⟩

/-- **Maximum principle before the critical line** (Greene, Sanchez-Tapia and Sontag 2020,
Theorems 1 and 6). Let `u` with trajectory `x` be time-optimal from `x₀` with failure time `T`,
where `x₀ ∈ Ω_c` and `x₀₁ > 0`. Let `t₁ > 0` be the first time on the critical line:
`x₁(t₁) + x₂(t₁) = V_c` and `x₁(t) + x₂(t) < V_c` for every `t ∈ [0, t₁)`. Then for every
`δ` with `0 < δ < t₁` there is an extremal lift `(p₀, p)` of `(x, u)` on `[0, t₁ - δ]`: `p₀ ≥ 0`,
`p` solves the adjoint equation (24), `(p₀, p(t)) ≠ 0`, `u` minimizes the Hamiltonian over
`[0, M]` almost everywhere, and the Hamiltonian vanishes almost everywhere.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, Theorem 1, and Section 4.2, Theorem 6. -/
public theorem exists_isExtremalLift_of_isTimeOptimal (P : Params) {x₀ : ℝ × ℝ}
    {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T t₁ δ : ℝ} (hopt : IsTimeOptimal P x₀ u x T)
    (hx₀ : x₀ ∈ preFailureRegion P) (hx₀₁ : 0 < x₀.1) (ht₁ : 0 < t₁)
    (hN : tumourVolume (x t₁) = P.Vc) (hbefore : ∀ t ∈ Ico 0 t₁, tumourVolume (x t) < P.Vc)
    (hδ : 0 < δ) (hδt : δ < t₁) :
    ∃ p₀ p, IsExtremalLift P u x (t₁ - δ) p₀ p
    := by
  -- The source assumes `x₀₁ > 0` and `t₁ > 0`; the extremal lift before the critical line
  -- needs neither.
  have _ := hx₀₁
  have _ := ht₁
  exact exists_isExtremalLift_before_contact P hopt hx₀ hN hbefore hδ hδt

end WantedExt.Biology.CancerGenomics.InducedResistanceDosingWanted
