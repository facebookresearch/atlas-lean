/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.ShiftPhase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.Calculus.MonotonePhase
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correlations of shifted logarithmic shells

Rescaling a product of two shells leaves a factor `1 / X`. In the separated case this
cancels the scale in the derivative of the oscillatory factor. In the nearly stationary
case it compensates for the length of the small-derivative interval.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Set Complex MeasureTheory
open scoped SchwartzMap ComplexConjugate ContDiff

variable (A : 𝓢(ℝ, ℂ))

/-- The integral of the product of the shell at height `t` and the conjugate of the
shell at height `s` translated by the real displacement `n`, with both cutoffs inactive. -/
@[expose] public def correlation (X G t s n : ℝ) : ℂ :=
  ∫ x : ℝ, piece A X G 0 t x * conj (piece A X G 0 s (x - n))

private def productWeight (p : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  weight A p.1 p.2.1 0 p.2.2.1 * conj (weight A p.1 p.2.1 0 p.2.2.2)

private def amplitude (p : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  -I * ↑(p.2.2.2 * (p.2.2.2 + p.1)) * productWeight A p

private def ampDeriv (p : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  fderiv ℝ (amplitude A) p (0, 0, 1, 1)

private def box : Set (ℝ × ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 2 ×ˢ Icc 1 4 ×ˢ Icc 1 4

private lemma product_smooth (p) (hp : p ∈ box) : ContDiffAt ℝ ∞ (productWeight A) p := by
  have ha := weight_smooth A (p := p) (l := Prod.fst) (z := fun q ↦ q.2.1)
    (d := fun _ ↦ 0) (u := fun q ↦ q.2.2.1) (by fun_prop) (by fun_prop) contDiffAt_const
    (by fun_prop) hp.1.1 (zero_lt_one.trans_le hp.2.2.1.1)
  have hb := weight_smooth A (p := p) (l := Prod.fst) (z := fun q ↦ q.2.1)
    (d := fun _ ↦ 0) (u := fun q ↦ q.2.2.2) (by fun_prop) (by fun_prop) contDiffAt_const
    (by fun_prop) hp.1.1 (zero_lt_one.trans_le hp.2.2.2.1)
  exact ha.mul (Complex.conjCLE.contDiff.contDiffAt.comp p hb)

private lemma amp_smooth (p) (hp : p ∈ box) : ContDiffAt ℝ ∞ (amplitude A) p := by
  refine (ContDiffAt.mul (contDiffAt_const (c := -I)) ?_).mul (product_smooth A p hp)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
    (f := fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2 * (q.2.2.2 + q.1)) (by fun_prop)

private lemma ampDeriv_smooth (p) (hp : p ∈ box) : ContDiffAt ℝ ∞ (ampDeriv A) p :=
  ((amp_smooth A p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private lemma amp_bounds : ∃ M : ℝ, 0 < M ∧ ∀ p ∈ box,
    ‖productWeight A p‖ ≤ M ∧ ‖amplitude A p‖ ≤ M ∧ ‖ampDeriv A p‖ ≤ M := by
  have hk : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (f := fun p ↦
    (productWeight A p, amplitude A p, ampDeriv A p)) (fun p hp ↦
      ((product_smooth A p hp).continuousAt.prodMk ((amp_smooth A p hp).continuousAt.prodMk
        (ampDeriv_smooth A p hp).continuousAt)).continuousWithinAt)
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun p hp ↦ ?_⟩
  simpa only [Prod.norm_def, max_le_iff] using (hC p hp).trans (le_max_right 1 C)

private def integrand (X G t s e u : ℝ) : ℂ :=
  (X⁻¹ : ℝ) • (productWeight A (X⁻¹, G / X, u, u + e) * shiftWave X t s e u)

private lemma rescale {X : ℝ} (hX : 0 < X) (G t s n : ℝ) :
    (∫ x : ℝ, piece A X G 0 t x * conj (piece A X G 0 s (x - n))) =
      ∫ u : ℝ, integrand A X G t s (-n / X) u := by
  let f (u : ℝ) := integrand A X G t s (-n / X) u
  have hc := Measure.integral_comp_mul_left f X⁻¹
  rw [inv_inv, abs_of_pos hX] at hc
  rw [← inv_smul_smul₀ hX.ne' (∫ u, f u), ← hc, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have e : (x - n) / X = x / X + -n / X := by ring
  change piece A X G 0 t x * conj (piece A X G 0 s (x - n)) = X⁻¹ • f (X⁻¹ * x)
  rw [show X⁻¹ * x = x / X by ring]
  simp only [f, piece, integrand, productWeight, shiftWave, e, real_smul, map_mul, conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I, ofReal_sub, sub_mul]
  rw [sub_eq_add_neg (_ * I : ℂ) (_ * I), Complex.exp_add, mul_neg]
  ring

private lemma off_overlap {X G t s e u : ℝ}
    (h : u ≤ 1 ∨ 4 ≤ u ∨ u + e ≤ 1 ∨ 4 ≤ u + e) : integrand A X G t s e u = 0 := by
  rcases h with h | h | h | h
  · simp [integrand, productWeight, weight_zero A _ _ _ (Or.inl h)]
  · simp [integrand, productWeight, weight_zero A _ _ _ (Or.inr h)]
  · simp [integrand, productWeight, weight_zero A _ _ _ (Or.inl h)]
  · simp [integrand, productWeight, weight_zero A _ _ _ (Or.inr h)]

private lemma restrict_overlap (X G t s e : ℝ) :
    ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 3 ∧
      (∀ u ∈ Icc a b, u ∈ Icc (1 : ℝ) 4) ∧
      ((∀ u ∈ Icc a b, u + e ∈ Icc (1 : ℝ) 4) ∨ a = b) ∧
      (∫ u : ℝ, integrand A X G t s e u) = ∫ u in a..b, integrand A X G t s e u := by
  let a := max 1 (1 - e)
  let b := min 4 (4 - e)
  have hs (u : ℝ) (hu : u ∉ Ioc a b) : integrand A X G t s e u = 0 := by
    apply off_overlap
    by_contra! h
    exact hu ⟨max_lt h.1 (by linarith [h.2.2.1]), le_min h.2.1.le (by linarith [h.2.2.2])⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  rcases le_or_gt a b with h | h
  · refine ⟨a, b, h, ?_, ?_, Or.inl ?_, (intervalIntegral.integral_of_le h).symm⟩
    · linarith [show 1 ≤ a from le_max_left _ _, show b ≤ 4 from min_le_left _ _]
    · exact fun _ hu ↦ ⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩
    · intro u hu
      exact ⟨by linarith [show 1 - e ≤ u from (le_max_right _ _).trans hu.1],
        by linarith [show u ≤ 4 - e from hu.2.trans (min_le_right _ _)]⟩
  · refine ⟨1, 1, le_rfl, by norm_num, by simp, Or.inr rfl, ?_⟩
    rw [Ioc_eq_empty_of_le h.le, setIntegral_empty, intervalIntegral.integral_same]

private lemma differentiated {X t s e u : ℝ} (hX : 0 < X) (hv : 0 < u + e)
    (G : ℝ) :
    ↑(shiftFactor X⁻¹ t s e u) * integrand A X G t s e u =
      amplitude A (X⁻¹, G / X, u, u + e) * (shiftWave X t s e u *
        (↑(shiftFactor X⁻¹ t s e u / (X * ((u + e) * (u + e + X⁻¹)))) * I)) := by
  have hx := Complex.ofReal_ne_zero.mpr hX.ne'
  have hq := Complex.ofReal_ne_zero.mpr (show (u + e) * (u + e + X⁻¹) ≠ 0 by positivity)
  rw [integrand, amplitude, real_smul, ofReal_inv, ofReal_div,
    ofReal_mul X ((u + e) * (u + e + X⁻¹))]
  suffices ∀ a b c x y : ℂ, x ≠ 0 → y ≠ 0 →
      a * (x⁻¹ * (b * c)) = -I * y * b * (c * (a / (x * y) * I)) from
    this _ _ _ _ _ hx hq
  intro a b c x y hx' hy'
  field_simp
  linear_combination a * b * c * Complex.I_sq

private lemma overlap_estimates {T X G t s e a b M : ℝ} (hM : 0 < M)
    (hm : ∀ p ∈ box, ‖productWeight A p‖ ≤ M ∧ ‖amplitude A p‖ ≤ M ∧ ‖ampDeriv A p‖ ≤ M)
    (hT : 0 < T) (ht : T / 2 ≤ t) (hX : 1 ≤ X) (hg : G / X ∈ Icc (0 : ℝ) 2)
    (hab : a ≤ b) (hl : b - a ≤ 3) (hu : ∀ x ∈ Icc a b, x ∈ Icc (1 : ℝ) 4)
    (hv : ∀ x ∈ Icc a b, x + e ∈ Icc (1 : ℝ) 4) :
    let J := ‖∫ x in a..b, integrand A X G t s e x‖
    J ≤ 3 * M / X ∧
    (∀ B : ℝ, 0 < B → (∀ x ∈ Icc a b, B ≤ |shiftFactor X⁻¹ t s e x|) → J ≤ 7 * M / B) ∧
    (∀ B : ℝ, 0 < B → B ^ 2 = T * |e| * X → J ≤ 3214 * M / B) := by
  have hx := zero_lt_one.trans_le hX
  have hi : X⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr hx).le, inv_le_one_of_one_le₀ hX⟩
  let p := fun x ↦ (X⁻¹, G / X, x, x + e)
  have hp (x) (h : x ∈ Icc a b) : p x ∈ box := ⟨hi, hg, hu x h, hv x h⟩
  have pu (x) (h : x ∈ Icc a b) := zero_lt_one.trans_le (hu x h).1
  have pv (x) (h : x ∈ Icc a b) := zero_lt_one.trans_le (hv x h).1
  let z := shiftWave X t s e
  let H := shiftFactor X⁻¹ t s e
  let dz := fun x ↦ z x * (↑(H x / (X * ((x + e) * (x + e + X⁻¹)))) * I)
  have hz (x) (_ : x ∈ Icc a b) : ‖z x‖ = 1 := norm_exp_ofReal_mul_I _
  have hd (x) (h : x ∈ Icc a b) : HasDerivAt z (dz x) x :=
    hasDerivAt_shiftWave hx (pu x h) (pv x h)
  have hc : ContinuousOn z (Icc a b) := HasDerivAt.continuousOn hd
  obtain ⟨D, hD, hDc, hsign, hlow⟩ := shiftFactor_derivative hT ht s hi hu hv
  have hcz : ContinuousOn dz (Icc a b) := by
    have ch : ContinuousOn H (Icc a b) := HasDerivAt.continuousOn hD
    have hn (x) (h : x ∈ Icc a b) : X * ((x + e) * (x + e + X⁻¹)) ≠ 0 := by
      have := pv x h
      positivity
    exact hc.mul ((Complex.continuous_ofReal.comp_continuousOn
      (ch.div (by fun_prop) hn)).mul_const I)
  have cp : Continuous p := by unfold p; fun_prop
  have ha (x) (h : x ∈ Icc a b) : HasDerivAt (amplitude A ∘ p) (ampDeriv A (p x)) x := by
    exact ((amp_smooth A _ (hp x h)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x X⁻¹).prodMk ((hasDerivAt_const x (G / X)).prodMk
        ((hasDerivAt_id' x).prodMk ((hasDerivAt_id' x).add_const e))))
  have ca : ContinuousOn (ampDeriv A ∘ p) (Icc a b) := fun x h ↦
    ((ampDeriv_smooth A _ (hp x h)).continuousAt.comp cp.continuousAt).continuousWithinAt
  have cf : ContinuousOn (integrand A X G t s e) (Icc a b) := by
    have cw : ContinuousOn (productWeight A ∘ p) (Icc a b) := fun x h ↦
      ((product_smooth A _ (hp x h)).continuousAt.comp cp.continuousAt).continuousWithinAt
    exact (cw.mul hc).const_smul X⁻¹
  have hf (x) (h : x ∈ Icc a b) : ‖integrand A X G t s e x‖ ≤ M / X := by
    change ‖X⁻¹ • (productWeight A (p x) * z x)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), norm_mul, hz x h, mul_one,
      div_eq_mul_inv, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hm _ (hp x h)).1 (inv_pos.mpr hx).le
  have hout (B : ℝ) (hB : 0 < B) (v w : ℝ) (hav : a ≤ v) (hvw : v ≤ w) (hwb : w ≤ b)
      (hsep : ∀ x ∈ Icc v w, B ≤ |H x|) : ‖∫ x in v..w, integrand A X G t s e x‖ ≤ 7 * M / B := by
    have sub := Icc_subset_Icc hav hwb
    have hs : (∀ x ∈ Icc v w, 0 ≤ D x) ∨ (∀ x ∈ Icc v w, D x ≤ 0) :=
      hsign.imp (fun h x hx ↦ h x (sub hx)) (fun h x hx ↦ h x (sub hx))
    refine (intervalIntegral.norm_integral_le_of_monotone_factor hvw hB
      (fun x h ↦ hD x (sub h)) (hDc.mono sub) hs hsep (fun x h ↦ ha x (sub h))
      (ca.mono sub) (fun x h ↦ (hm _ (hp x (sub h))).2.1) (fun x h ↦ (hm _ (hp x (sub h))).2.2)
      (fun x h ↦ hd x (sub h)) (hcz.mono sub) (fun x h ↦ hz x (sub h))
      (fun x h ↦ differentiated A hx (pv x (sub h)) G)).trans ?_
    gcongr
    linarith
  refine ⟨?_, fun B hB ↦ hout B hB a b le_rfl hab le_rfl, ?_⟩
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M / X) ?_).trans ?_
    · rw [uIoc_of_le hab]
      exact fun x h ↦ hf x (Ioc_subset_Icc_self h)
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ M / X)).trans_eq (by ring)
  · intro B hB he
    have he0 : 0 < |e| := by
      by_contra! h
      rw [le_antisymm h (abs_nonneg _), mul_zero, zero_mul] at he
      nlinarith
    refine (intervalIntegral.norm_integral_le_of_factor_deriv hab hB (by positivity)
      (by positivity) hD hlow cf hf (hout B hB)).trans_eq ?_
    have he' : T * |e| = B ^ 2 / X := (eq_div_iff hx.ne').mpr he.symm
    rw [he']
    field_simp
    ring

/-- **Shifted shell estimates.** For each Schwartz function `A` there exists `C > 0` such
that for `T > 0`, `t ≥ T/2`, `X ≥ 1` and `0 ≤ G/X ≤ 2`, the norm of the correlation at heights
`t, s` and real shift `n` is at most `C/X`. With no shift it is also at most `C/|s - t|` if
`s ≠ t`. For `n ≠ 0` it is at most `C/√(T|n|)`, and at most `CX/(T|n|)` if
`|n| > 40 X |s - t|/T`. -/
public theorem correlation_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ T X G t s n : ℝ, 0 < T → T / 2 ≤ t → 1 ≤ X →
      G / X ∈ Icc (0 : ℝ) 2 →
      ‖correlation A X G t s n‖ ≤ C / X ∧
      (n = 0 → s ≠ t → ‖correlation A X G t s n‖ ≤ C / |s - t|) ∧
      (n ≠ 0 → ‖correlation A X G t s n‖ ≤ C / Real.sqrt (T * |n|)) ∧
      (n ≠ 0 → 40 * X * |s - t| / T < |n| → ‖correlation A X G t s n‖ ≤ C * X / (T * |n|)) := by
  obtain ⟨M, hM, hm⟩ := amp_bounds A
  refine ⟨3214 * M, by positivity, ?_⟩
  intro T X G t s n hT ht hX hg
  have hx := zero_lt_one.trans_le hX
  obtain ⟨a, b, hab, hl, hu, hv, he⟩ := restrict_overlap A X G t s (-n / X)
  rw [correlation, rescale A hx, he]
  rcases hv with hv | rfl
  case inr =>
    rw [intervalIntegral.integral_same, norm_zero]
    exact ⟨by positivity, fun _ _ ↦ by positivity, fun _ ↦ by positivity,
      fun _ _ ↦ by positivity⟩
  have hb := overlap_estimates A (s := s) hM hm hT ht hX hg hab hl hu hv
  refine ⟨hb.1.trans (by gcongr; linarith), ?_, ?_, ?_⟩
  · rintro rfl hst
    have hst' := abs_pos.mpr (sub_ne_zero.mpr hst)
    refine (hb.2.1 |s - t| hst' ?_).trans (by gcongr; linarith)
    intro x h
    have hxx := zero_lt_one.trans_le (hu x h).1
    simp [shiftFactor, mul_div_cancel_right₀ _ (by positivity : x * (x + X⁻¹) ≠ 0)]
  · intro hn
    have hn' := abs_pos.mpr hn
    apply hb.2.2 _ (by positivity)
    rw [Real.sq_sqrt (by positivity), abs_div, abs_neg, abs_of_pos hx]
    field_simp
  · intro hn hfar
    have hn' := abs_pos.mpr hn
    have hsep : |s - t| < T * |n| / (40 * X) := by
      rw [div_lt_iff₀ hT] at hfar
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hi : X⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr hx).le, inv_le_one_of_one_le₀ hX⟩
    refine (hb.2.1 (T * |n| / (40 * X)) (by positivity) ?_).trans ?_
    · intro x h
      refine le_trans ?_ (shiftFactor_separation hT ht hi (hu x h) (hv x h))
      rw [abs_div, abs_neg, abs_of_pos hx]
      linarith only [hsep, show T * (|n| / X) / 20 = 2 * (T * |n| / (40 * X)) by ring]
    · rw [div_div_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_pos hM hx]

end MetaMathlibExt.ZetaTwelfthMoment
