/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.StarMapEnergy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The comparison inequality for subharmonic star maps

For a subharmonic star map and a tent function, this file proves an inequality between the
integrals of `v ^ 2` and of the squares of the weak partial derivatives of `v`.
-/

public section

open Set MeasureTheory Real Filter Topology Function

namespace ValueDistribution

attribute [local instance] isFiniteMeasure_cylinder isFiniteMeasure_rect

-- The integral of a symmetric tent function.
theorem integral_tent {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    ∫ x in -h₁..h₂, tent h₁ h₂ x = (h₁ + h₂) / 2 := by
  have h := integral_tent_mul_deriv_two hh₁ hh₂ (φ := fun t ↦ t ^ 2 / 2) (φ' := fun t ↦ t)
    (φ'' := fun _ ↦ 1) (fun t ↦ by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1
      simp) (fun t ↦ hasDerivAt_id t) continuous_const 0
  simp only [mul_one] at h
  rw [h]
  field_simp
  ring

-- Interchange of the integral over `rect R` with an integral over an interval, for a bounded
-- measurable integrand.
theorem setIntegral_rect_integral_swap {R a b M : ℝ} (hab : a ≤ b) {χ k : ℝ → ℝ}
    (hχ : Continuous χ) (hk : Continuous k) {F : ℝ × ℝ → ℝ → ℝ} (hF : Measurable (uncurry F))
    (hM : ∀ p ∈ rect R, ∀ β ∈ Icc a b, |F p β| ≤ M) :
    Integrable (fun p ↦ χ p.1 * ∫ β in a..b, k β * F p β) (volume.restrict (rect R)) ∧
      IntervalIntegrable (fun β ↦ k β * ∫ p in rect R, χ p.1 * F p β) volume a b ∧
      ∫ p in rect R, χ p.1 * ∫ β in a..b, k β * F p β =
        ∫ β in a..b, k β * ∫ p in rect R, χ p.1 * F p β := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hχ.continuousOn
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hk.continuousOn
  have hint : Integrable (uncurry fun p β ↦ χ p.1 * (k β * F p β))
      ((volume.restrict (rect R)).prod (volume.restrict (Ioc a b))) := by
    refine Integrable.of_bound (C := C * (K * M)) ?_ ?_
    · exact ((hχ.measurable.comp (measurable_fst.comp measurable_fst)).mul
        ((hk.measurable.comp measurable_snd).mul hF)).aestronglyMeasurable
    · have h1 : ∀ᵐ z ∂(volume.restrict (rect R)).prod (volume.restrict (Ioc a b)),
          z ∈ rect R ×ˢ Ioc a b := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem ((measurableSet_rect R).prod measurableSet_Ioc)
      filter_upwards [h1] with z hz
      have h2 := hC z.1.1 hz.1.1
      have h3 := hK z.2 ⟨hz.2.1.le, hz.2.2⟩
      have h4 := hM z.1 hz.1 z.2 ⟨hz.2.1.le, hz.2.2⟩
      have h5 := (norm_nonneg _).trans h2
      have h6 := (norm_nonneg _).trans h3
      simp only [uncurry, norm_mul]
      exact mul_le_mul h2 (mul_le_mul h3 h4 (norm_nonneg _) h6) (by positivity) h5
  have e1 : (fun p : ℝ × ℝ ↦ χ p.1 * ∫ β in a..b, k β * F p β) =
      fun p ↦ ∫ β in Ioc a b, χ p.1 * (k β * F p β) := by
    ext p
    rw [intervalIntegral.integral_of_le hab, integral_const_mul]
  have e2 (β : ℝ) : ∫ p in rect R, χ p.1 * (k β * F p β) =
      k β * ∫ p in rect R, χ p.1 * F p β := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact hint.integral_prod_left
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint.integral_prod_right.congr (Eventually.of_forall fun β ↦ e2 β)
  · rw [e1, integral_integral_swap hint, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (Eventually.of_forall fun β ↦ e2 β)

namespace IsSubharmonicStarMap

variable {B : Type*} {u : B → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}

-- The tent inequality for the pairing of a subharmonic star map, at almost every point.
theorem ae_tent_pairing_nonpos [Countable B] (h : IsSubharmonicStarMap u v) {h₁ h₂ τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hτ : 0 < τ) :
    ∀ᵐ p : ℝ × ℝ, (∫ β in -τ..τ, tent τ τ β * (pairing u v p (p.1 - h₁, p.2 + β) / h₁ +
        pairing u v p (p.1 + h₂, p.2 + β) / h₂ -
          (1 / h₁ + 1 / h₂) * pairing u v p (p.1, p.2 + β))) +
      ∫ x in -h₁..h₂, tent h₁ h₂ x * ((pairing u v p (p.1 + x, p.2 - τ) +
        pairing u v p (p.1 + x, p.2 + τ) - 2 * pairing u v p (p.1 + x, p.2)) / τ) ≤ 0 := by
  have h1 := fun b ↦ ae_tent_inequality
    (h.measurable_height.sub ((h.measurable_coord b).const_mul 2)) (h.bounded_coord b)
    (h.subharmonic_coord b) hh₁ hh₂ hτ
  filter_upwards [ae_all_iff.2 h1] with p hp
  obtain ⟨hv, ⟨h0, h0'⟩ | ⟨b, hb, hb'⟩⟩ := h.isStarPoint p
  · have h2 (q : ℝ × ℝ) : pairing u v p q = 0 := starPairing_eq_zero_of_forall h0' h0
    simp [h2]
  · have h2 (q : ℝ × ℝ) : pairing u v p q = -v p * (v q - 2 * u b q) := by
      rw [pairing, starPairing_eq_of_forall_ne (x := fun b ↦ u b p) hb hb']
      ring
    have h3 := hp b
    simp only [Pi.sub_apply] at h3
    have h4 := mul_nonneg hv h3
    rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul] at h4
    rw [← neg_nonneg, neg_add, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
    convert h4 using 2
    · refine intervalIntegral.integral_congr fun β _ ↦ ?_
      simp only [h2]
      ring
    · refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [h2]
      ring

-- **Energy in the second variable**, for translations in both directions.
theorem setIntegral_mul_distSq_snd_le' [Countable B] (h : IsSubharmonicStarMap u v) {R : ℝ}
    (hR : 0 < R) {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχ0 : ∀ s, 0 ≤ χ s) {t : ℝ} (ht : |t| ≤ 2 * π) :
    ∫ p in rect R, χ p.1 * distSq u v p (p.1, p.2 + t) ≤
      t ^ 2 * ∫ p in rect R, χ p.1 * gθ p ^ 2 := by
  rcases le_total 0 t with h0 | h0
  · exact h.setIntegral_mul_distSq_snd_le hR hg hχ hχ0 h0 (by rwa [abs_of_nonneg h0] at ht)
  · rw [abs_of_nonpos h0] at ht
    have h1 := h.setIntegral_mul_distSq_snd_le hR hg hχ hχ0 (t := -t) (by linarith) ht
    rw [neg_sq] at h1
    refine le_trans (le_of_eq ?_) h1
    have h2 := setIntegral_rect_shift_snd (R := R) (χ := χ)
      (F := fun p ↦ distSq u v p (p.1, p.2 + t))
      (h.integrable_mul_distSq hχ (S := R) measurable_id (by fun_prop)
        (fun p hp ↦ abs_le.2 hp.1) (fun p hp ↦ abs_le.2 hp.1))
      (Eventually.of_forall fun p ↦ by
        have e : p.2 + 2 * π + t = p.2 + t + 2 * π := by ring
        simp only [e, h.distSq_periodic_right, h.distSq_periodic_left]) (t := -t) (by linarith) ht
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [neg_add_cancel_right]
    congr 1
    exact starDistSq_comm _ _ _ _

-- The pairing varies little under small translations in the second variable.
theorem setIntegral_mul_pairing_sub_le [Countable B] (h : IsSubharmonicStarMap u v) {R H : ℝ}
    (hR : 0 < R) {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχ0 : ∀ s, 0 ≤ χ s) (hχs : ∀ s, R - H < |s| → χ s = 0) {x : ℝ}
    (hx : |x| ≤ H) {τ β : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 2 * π) (hβ : |β| ≤ τ) :
    (∫ p in rect R, χ p.1 * pairing u v p (p.1 + x, p.2)) - τ / 2 *
        ((∫ p in rect R, χ p.1 * v p ^ 2) + ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2) ≤
      ∫ p in rect R, χ p.1 * pairing u v p (p.1 + x, p.2 + β) := by
  have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ)) (rect_subset_cylinder R)
  have hS (p : ℝ × ℝ) (hp : p ∈ cylinder R) : |p.1| ≤ R + |x| :=
    (abs_le.2 hp.1).trans (by linarith [abs_nonneg x])
  have hS' (p : ℝ × ℝ) (hp : p ∈ cylinder R) : |p.1 + x| ≤ R + |x| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_le.2 hp.1) _)
  have i1 := (h.integrable_mul_pairing hχ (a := fun p ↦ p) (b := fun p ↦ (p.1 + x, p.2))
    measurable_id (by fun_prop) hS hS').mono_measure hres
  have i2 := (h.integrable_mul_pairing hχ (a := fun p ↦ p) (b := fun p ↦ (p.1 + x, p.2 + β))
    measurable_id (by fun_prop) hS hS').mono_measure hres
  have i3 := (h.integrable_mul_sq hχ (a := fun p ↦ p) measurable_id hS).mono_measure hres
  have i4 := (h.integrable_mul_distSq hχ (a := fun p ↦ (p.1 + x, p.2))
    (b := fun p ↦ (p.1 + x, p.2 + β)) (by fun_prop) (by fun_prop) hS' hS').mono_measure hres
  have hχx : Continuous fun s ↦ χ (s - x) := hχ.comp (by fun_prop)
  have e1 : ∫ p in rect R, χ p.1 * distSq u v (p.1 + x, p.2) (p.1 + x, p.2 + β) ≤
      τ ^ 2 * ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2 := by
    rw [setIntegral_rect_shift_fst hχs (fun p ↦ distSq u v p (p.1, p.2 + β)) hx]
    refine (h.setIntegral_mul_distSq_snd_le' hR hg hχx (fun s ↦ hχ0 _) (hβ.trans hτ')).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun p ↦ mul_nonneg (hχ0 _) (sq_nonneg _))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
  have hpt (p : ℝ × ℝ) : χ p.1 * pairing u v p (p.1 + x, p.2) -
      χ p.1 * pairing u v p (p.1 + x, p.2 + β) ≤ τ / 2 * (χ p.1 * v p ^ 2) +
        1 / (2 * τ) * (χ p.1 * distSq u v (p.1 + x, p.2) (p.1 + x, p.2 + β)) := by
    have h1 := (h.isStarPoint p).starPairing_sub_sq_le (h.isStarPoint (p.1 + x, p.2))
      (h.isStarPoint (p.1 + x, p.2 + β))
    set a := pairing u v p (p.1 + x, p.2) - pairing u v p (p.1 + x, p.2 + β) with ha
    set d := distSq u v (p.1 + x, p.2) (p.1 + x, p.2 + β) with hd
    have hd0 : 0 ≤ d := h.distSq_nonneg _ _
    have h2 : a ^ 2 ≤ v p ^ 2 * d := h1
    have h3 : a ≤ τ / 2 * v p ^ 2 + 1 / (2 * τ) * d := by
      have h4 : 0 ≤ τ / 2 * v p ^ 2 + 1 / (2 * τ) * d := by positivity
      refine le_of_sq_le_sq ?_ h4
      refine h2.trans ?_
      have h5 : (τ / 2 * v p ^ 2 + 1 / (2 * τ) * d) ^ 2 - v p ^ 2 * d =
          (τ / 2 * v p ^ 2 - 1 / (2 * τ) * d) ^ 2 := by
        field_simp
        ring
      nlinarith [sq_nonneg (τ / 2 * v p ^ 2 - 1 / (2 * τ) * d)]
    calc _ = χ p.1 * a := by rw [ha]; ring
      _ ≤ χ p.1 * (τ / 2 * v p ^ 2 + 1 / (2 * τ) * d) := mul_le_mul_of_nonneg_left h3 (hχ0 _)
      _ = _ := by ring
  have h5 := integral_mono (i1.sub i2) ((i3.const_mul (τ / 2)).add (i4.const_mul (1 / (2 * τ))))
    hpt
  rw [integral_sub' i1 i2, integral_add' (i3.const_mul _) (i4.const_mul _), integral_const_mul,
    integral_const_mul] at h5
  have h6 : 1 / (2 * τ) * ∫ p in rect R, χ p.1 * distSq u v (p.1 + x, p.2) (p.1 + x, p.2 + β) ≤
      τ / 2 * ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2 := by
    calc _ ≤ 1 / (2 * τ) * (τ ^ 2 * ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by field_simp
  linarith

-- The mixed second difference of the pairing is bounded by the energies in the second variable.
theorem two_mul_setIntegral_mul_pairing_sub_le [Countable B] (h : IsSubharmonicStarMap u v)
    {R H : ℝ} (hR : 0 < R) {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχ0 : ∀ s, 0 ≤ χ s) (hχs : ∀ s, R - H < |s| → χ s = 0) {x : ℝ}
    (hx : |x| ≤ H) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 2 * π) :
    2 * (∫ p in rect R, χ p.1 * pairing u v p (p.1 + x, p.2)) -
        (∫ p in rect R, χ p.1 * pairing u v p (p.1 + x, p.2 - τ)) -
        (∫ p in rect R, χ p.1 * pairing u v p (p.1 + x, p.2 + τ)) ≤
      τ ^ 2 / 2 * ((∫ p in rect R, χ p.1 * gθ p ^ 2) +
        ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2) := by
  have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ)) (rect_subset_cylinder R)
  have hS (p : ℝ × ℝ) (hp : p ∈ cylinder R) : |p.1| ≤ R + |x| :=
    (abs_le.2 hp.1).trans (by linarith [abs_nonneg x])
  have hS' (p : ℝ × ℝ) (hp : p ∈ cylinder R) : |p.1 + x| ≤ R + |x| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_le.2 hp.1) _)
  have hint {a b : ℝ × ℝ → ℝ × ℝ} (ha : Measurable a) (hb : Measurable b)
      (haS : ∀ p ∈ cylinder R, |(a p).1| ≤ R + |x|) (hbS : ∀ p ∈ cylinder R, |(b p).1| ≤ R + |x|) :=
    (h.integrable_mul_pairing hχ ha hb haS hbS).mono_measure hres
  -- translate two of the integrals
  have e1 : ∫ p in rect R, χ p.1 * pairing u v p (p.1 + x, p.2 - τ) =
      ∫ p in rect R, χ p.1 * pairing u v (p.1, p.2 + τ) (p.1 + x, p.2) := by
    have h1 := setIntegral_rect_shift_snd (R := R) (χ := χ)
      (F := fun p ↦ pairing u v p (p.1 + x, p.2 - τ))
      (h.integrable_mul_pairing hχ (a := fun p ↦ p) (b := fun p ↦ (p.1 + x, p.2 - τ))
        measurable_id (by fun_prop) hS hS')
      (Eventually.of_forall fun p ↦ by
        have e : p.2 + 2 * π - τ = p.2 - τ + 2 * π := by ring
        simp only [e, h.pairing_periodic_right, h.pairing_periodic_left]) hτ.le hτ'
    rw [← h1]
    simp only [add_sub_cancel_right]
  have e2 : ∫ p in rect R, χ p.1 * pairing u v p (p.1 + x, p.2) =
      ∫ p in rect R, χ p.1 * pairing u v (p.1, p.2 + τ) (p.1 + x, p.2 + τ) := by
    have h1 := setIntegral_rect_shift_snd (R := R) (χ := χ)
      (F := fun p ↦ pairing u v p (p.1 + x, p.2))
      (h.integrable_mul_pairing hχ (a := fun p ↦ p) (b := fun p ↦ (p.1 + x, p.2))
        measurable_id (by fun_prop) hS hS')
      (Eventually.of_forall fun p ↦ by
        simp only [h.pairing_periodic_right, h.pairing_periodic_left]) hτ.le hτ'
    exact h1.symm
  have i1 := hint (a := fun p ↦ p) (b := fun p ↦ (p.1 + x, p.2)) measurable_id (by fun_prop) hS hS'
  have i2 := hint (a := fun p ↦ (p.1, p.2 + τ)) (b := fun p ↦ (p.1 + x, p.2 + τ)) (by fun_prop)
    (by fun_prop) hS hS'
  have i3 := hint (a := fun p ↦ (p.1, p.2 + τ)) (b := fun p ↦ (p.1 + x, p.2)) (by fun_prop)
    (by fun_prop) hS hS'
  have i4 := hint (a := fun p ↦ p) (b := fun p ↦ (p.1 + x, p.2 + τ)) measurable_id (by fun_prop)
    hS hS'
  have j1 := (h.integrable_mul_distSq hχ (a := fun p ↦ p) (b := fun p ↦ (p.1, p.2 + τ))
    measurable_id (by fun_prop) hS hS).mono_measure hres
  have j2 := (h.integrable_mul_distSq hχ (a := fun p ↦ (p.1 + x, p.2))
    (b := fun p ↦ (p.1 + x, p.2 + τ)) (by fun_prop) (by fun_prop) hS' hS').mono_measure hres
  have hχx : Continuous fun s ↦ χ (s - x) := hχ.comp (by fun_prop)
  have habsτ : |τ| ≤ 2 * π := by rwa [abs_of_pos hτ]
  have k1 := h.setIntegral_mul_distSq_snd_le' hR hg hχ hχ0 habsτ
  have k2 : ∫ p in rect R, χ p.1 * distSq u v (p.1 + x, p.2) (p.1 + x, p.2 + τ) ≤
      τ ^ 2 * ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2 := by
    rw [setIntegral_rect_shift_fst hχs (fun p ↦ distSq u v p (p.1, p.2 + τ)) hx]
    exact h.setIntegral_mul_distSq_snd_le' hR hg hχx (fun s ↦ hχ0 _) habsτ
  have hpt (p : ℝ × ℝ) :
      χ p.1 * pairing u v p (p.1 + x, p.2) +
        χ p.1 * pairing u v (p.1, p.2 + τ) (p.1 + x, p.2 + τ) -
        (χ p.1 * pairing u v (p.1, p.2 + τ) (p.1 + x, p.2) +
          χ p.1 * pairing u v p (p.1 + x, p.2 + τ)) ≤
      1 / 2 * (χ p.1 * distSq u v p (p.1, p.2 + τ)) +
        1 / 2 * (χ p.1 * distSq u v (p.1 + x, p.2) (p.1 + x, p.2 + τ)) := by
    have h1 := (h.isStarPoint p).starPairing_add_sub_le (h.isStarPoint (p.1, p.2 + τ))
      (h.isStarPoint (p.1 + x, p.2)) (h.isStarPoint (p.1 + x, p.2 + τ))
    have h2 := mul_le_mul_of_nonneg_left h1 (hχ0 p.1)
    simp only [pairing, distSq]
    linarith
  have h5 := integral_mono ((i1.add i2).sub (i3.add i4))
    ((j1.const_mul (1 / 2)).add (j2.const_mul (1 / 2))) hpt
  rw [integral_sub' (i1.add i2) (i3.add i4), integral_add' i1 i2, integral_add' i3 i4,
    integral_add' (j1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul,
    ← e2, ← e1] at h5
  linarith

-- Integrals of shifted test functions against `gθ ^ 2` are bounded measurable functions of the
-- shift.
theorem intervalIntegrable_mul_setIntegral_shift {R a b : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : StronglyMeasurable g) (hg2 : Integrable (fun p ↦ g p ^ 2) (volume.restrict (rect R)))
    {χ k : ℝ → ℝ} (hχ : Continuous χ) {C : ℝ} (hC : ∀ s, |χ s| ≤ C) (hk : Continuous k) :
    IntervalIntegrable (fun x ↦ k x * ∫ p in rect R, χ (p.1 - x) * g p ^ 2) volume a b := by
  have hJm : StronglyMeasurable fun r ↦ ∫ p in rect R, χ (p.1 - r) * g p ^ 2 := by
    have h1 : StronglyMeasurable fun z : ℝ × (ℝ × ℝ) ↦ χ (z.2.1 - z.1) * g z.2 ^ 2 :=
      (hχ.stronglyMeasurable.comp_measurable (g := fun z : ℝ × (ℝ × ℝ) ↦ z.2.1 - z.1)
        (by fun_prop)).mul ((hg.comp_measurable measurable_snd).pow 2)
    exact h1.integral_prod_right'
  have h1 : IntervalIntegrable (fun r ↦ ∫ p in rect R, χ (p.1 - r) * g p ^ 2) volume a b := by
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := C * ∫ p in rect R, g p ^ 2) ?_
      hJm.aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
    · rw [uIoc]
      exact measure_Ioc_lt_top.ne
    · rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun p ↦ norm_nonneg _) (hg2.const_mul C)
        (Eventually.of_forall fun p ↦ ?_))
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)
  exact h1.continuousOn_mul hk.continuousOn

-- Translation in the second variable does not change the integrals of `v ^ 2`.
theorem setIntegral_mul_sq_shift_snd (h : IsSubharmonicStarMap u v) {R : ℝ} {χ : ℝ → ℝ}
    (hχ : Continuous χ) {t : ℝ} (ht : |t| ≤ 2 * π) :
    ∫ p in rect R, χ p.1 * v (p.1, p.2 + t) ^ 2 = ∫ p in rect R, χ p.1 * v p ^ 2 := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    exact setIntegral_rect_shift_snd (F := fun p ↦ v p ^ 2)
      (h.integrable_mul_sq hχ (a := fun p ↦ p) (S := R) measurable_id fun p hp ↦ abs_le.2 hp.1)
      (Eventually.of_forall fun p ↦ by simp only [h.periodic_height]) h0 ht
  · rw [abs_of_nonpos h0] at ht
    have h1 := setIntegral_rect_shift_snd (R := R) (χ := χ) (F := fun p ↦ v (p.1, p.2 + t) ^ 2)
      (h.integrable_mul_sq hχ (a := fun p ↦ (p.1, p.2 + t)) (S := R) (by fun_prop)
        fun p hp ↦ abs_le.2 hp.1)
      (Eventually.of_forall fun p ↦ by
        have e : p.2 + 2 * π + t = p.2 + t + 2 * π := by ring
        simp only [e, h.periodic_height]) (t := -t) (by linarith) ht
    rw [← h1]
    simp only [neg_add_cancel_right]

-- **Comparison inequality** for a subharmonic star map: the outcome of testing the subharmonicity
-- of the functions `v - 2 * u b` with `u b` times a tent function.
theorem tent_comparison [Countable B] (h : IsSubharmonicStarMap u v) {R H : ℝ} (hR : 0 < R)
    {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ s, 0 ≤ χ s) (hχs : ∀ s, R - H < |s| → χ s = 0) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) (hh₁' : 2 * h₁ ≤ H) (hh₂' : h₂ ≤ H) :
    ((∫ p in rect R, χ (p.1 + h₁) * v p ^ 2) - ∫ p in rect R, χ p.1 * v p ^ 2) / h₁ -
          (∫ r in 0..h₁, ∫ p in rect R, χ (p.1 + r) * gs p ^ 2) +
        (((∫ p in rect R, χ (p.1 - h₂) * v p ^ 2) - ∫ p in rect R, χ p.1 * v p ^ 2) / h₂ -
          ∫ r in 0..h₂, ∫ p in rect R, χ (p.1 - r) * gs p ^ 2) ≤
      ∫ x in -h₁..h₂, tent h₁ h₂ x * ((∫ p in rect R, χ p.1 * gθ p ^ 2) +
        ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2) := by
  have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ)) (rect_subset_cylinder R)
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨C₀, hC₀⟩ : ∃ C, ∀ s, |χ s| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(R - H)) (b := R - H)).exists_bound_of_continuousOn
      hχ.continuousOn
    refine ⟨max C 0, fun s ↦ ?_⟩
    by_cases hs : |s| ≤ R - H
    · exact (hC s (abs_le.1 hs)).trans (le_max_left _ _)
    · rw [hχs s (not_le.1 hs), abs_zero]
      exact le_max_right _ _
  have hgθ2 : Integrable (fun p ↦ gθ p ^ 2) (volume.restrict (rect R)) :=
    hg.memLp_snd.integrable_sq.mono_measure hres
  set I₀ := ∫ p in rect R, χ p.1 * v p ^ 2 with hI₀
  set K₀ := ∫ p in rect R, χ p.1 * gθ p ^ 2 with hK₀
  set E : ℝ → ℝ → ℝ := fun x β ↦ ∫ p in rect R, χ p.1 * pairing u v p (p.1 + x, p.2 + β) with hE
  set Kx : ℝ → ℝ := fun x ↦ ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2 with hKx
  have hK₀0 : 0 ≤ K₀ := integral_nonneg fun p ↦ mul_nonneg (hχ0 _) (sq_nonneg _)
  have hKx0 (x : ℝ) : 0 ≤ Kx x := integral_nonneg fun p ↦ mul_nonneg (hχ0 _) (sq_nonneg _)
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun p ↦ mul_nonneg (hχ0 _) (sq_nonneg _)
  have hx₁ : |(-h₁)| ≤ H := by rw [abs_neg, abs_of_pos hh₁]; linarith
  have hx₂ : |h₂| ≤ H := by rwa [abs_of_pos hh₂]
  have hxI {x : ℝ} (hx : x ∈ Icc (-h₁) h₂) : |x| ≤ H := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  set S := R + h₁ + h₂ with hS
  have hS0 (p : ℝ × ℝ) (hp : p ∈ cylinder R) : |p.1| ≤ S :=
    (abs_le.2 hp.1).trans (by linarith)
  have hSx {x : ℝ} (hx : x ∈ Icc (-h₁) h₂) (p : ℝ × ℝ) (hp : p ∈ cylinder R) : |p.1 + x| ≤ S := by
    have h1 := abs_le.1 (abs_le.2 hp.1)
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hm₁ : -h₁ ∈ Icc (-h₁) h₂ := ⟨le_rfl, by linarith⟩
  have hm₂ : h₂ ∈ Icc (-h₁) h₂ := ⟨by linarith, le_rfl⟩
  have hm₀ : (0 : ℝ) ∈ Icc (-h₁) h₂ := ⟨by linarith, hh₂.le⟩
  have hEi {x : ℝ} (hx : x ∈ Icc (-h₁) h₂) (β : ℝ) :
      Integrable (fun p ↦ χ p.1 * pairing u v p (p.1 + x, p.2 + β)) (volume.restrict (rect R)) :=
    (h.integrable_mul_pairing hχ (a := fun p ↦ p) (b := fun p ↦ (p.1 + x, p.2 + β))
      measurable_id (by fun_prop) hS0 (hSx hx)).mono_measure hres
  -- the integrated tent inequality
  have hmain (τ : ℝ) (hτ : 0 < τ) :
      IntervalIntegrable (fun β ↦ tent τ τ β *
        (E (-h₁) β / h₁ + E h₂ β / h₂ - (1 / h₁ + 1 / h₂) * E 0 β)) volume (-τ) τ ∧
      IntervalIntegrable (fun x ↦ tent h₁ h₂ x * ((E x (-τ) + E x τ - 2 * E x 0) / τ))
        volume (-h₁) h₂ ∧
      (∫ β in -τ..τ, tent τ τ β *
          (E (-h₁) β / h₁ + E h₂ β / h₂ - (1 / h₁ + 1 / h₂) * E 0 β)) +
        ∫ x in -h₁..h₂, tent h₁ h₂ x * ((E x (-τ) + E x τ - 2 * E x 0) / τ) ≤ 0 := by
    obtain ⟨M, hM⟩ := h.bounded S
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 (by rw [abs_zero, hS]; linarith))
    have hP (p q : ℝ × ℝ) (hp : |p.1| ≤ S) (hq : |q.1| ≤ S) : |pairing u v p q| ≤ M * M :=
      (h.abs_pairing_le p q).trans (mul_le_mul ((le_abs_self _).trans (hM p.1 p.2 hp))
        ((le_abs_self _).trans (hM q.1 q.2 hq)) (h.height_nonneg q) hM0)
    have hmp {b : (ℝ × ℝ) × ℝ → ℝ × ℝ} (hb : Measurable b) :
        Measurable fun z : (ℝ × ℝ) × ℝ ↦ pairing u v z.1 (b z) :=
      h.measurable_pairing.comp (measurable_fst.prodMk hb)
    let F₁ : ℝ × ℝ → ℝ → ℝ := fun p β ↦ pairing u v p (p.1 - h₁, p.2 + β) / h₁ +
      pairing u v p (p.1 + h₂, p.2 + β) / h₂ - (1 / h₁ + 1 / h₂) * pairing u v p (p.1, p.2 + β)
    let F₂ : ℝ × ℝ → ℝ → ℝ := fun p x ↦ (pairing u v p (p.1 + x, p.2 - τ) +
      pairing u v p (p.1 + x, p.2 + τ) - 2 * pairing u v p (p.1 + x, p.2)) / τ
    have hF₁ : Measurable (uncurry F₁) := by
      have a1 := hmp (b := fun z ↦ (z.1.1 - h₁, z.1.2 + z.2)) (by fun_prop)
      have a2 := hmp (b := fun z ↦ (z.1.1 + h₂, z.1.2 + z.2)) (by fun_prop)
      have a3 := hmp (b := fun z ↦ (z.1.1, z.1.2 + z.2)) (by fun_prop)
      exact ((a1.div_const _).add (a2.div_const _)).sub (a3.const_mul _)
    have hF₂ : Measurable (uncurry F₂) := by
      have a1 := hmp (b := fun z ↦ (z.1.1 + z.2, z.1.2 - τ)) (by fun_prop)
      have a2 := hmp (b := fun z ↦ (z.1.1 + z.2, z.1.2 + τ)) (by fun_prop)
      have a3 := hmp (b := fun z ↦ (z.1.1 + z.2, z.1.2)) (by fun_prop)
      exact ((a1.add a2).sub (a3.const_mul _)).div_const _
    have hF₁b : ∀ p ∈ rect R, ∀ β ∈ Icc (-τ) τ, |F₁ p β| ≤
        M * M / h₁ + M * M / h₂ + (1 / h₁ + 1 / h₂) * (M * M) := by
      intro p hp β _
      have hpc := rect_subset_cylinder R hp
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_div, abs_of_pos hh₁]
        exact div_le_div_of_nonneg_right (hP _ _ (hS0 p hpc) (hSx hm₁ p hpc)) hh₁.le
      · rw [abs_div, abs_of_pos hh₂]
        exact div_le_div_of_nonneg_right (hP _ _ (hS0 p hpc) (hSx hm₂ p hpc)) hh₂.le
      · rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (hP _ _ (hS0 p hpc) (hS0 p hpc)) (by positivity)
    have hF₂b : ∀ p ∈ rect R, ∀ x ∈ Icc (-h₁) h₂, |F₂ p x| ≤
        (M * M + M * M + 2 * (M * M)) / τ := by
      intro p hp x hx
      have hpc := rect_subset_cylinder R hp
      simp only [F₂]
      rw [abs_div, abs_of_pos hτ]
      refine div_le_div_of_nonneg_right ?_ hτ.le
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact hP _ _ (hS0 p hpc) (hSx hx p hpc)
      · exact hP _ _ (hS0 p hpc) (hSx hx p hpc)
      · rw [abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hP _ _ (hS0 p hpc) (hSx hx p hpc)) zero_le_two
    obtain ⟨a1, a2, a3⟩ := setIntegral_rect_integral_swap (by linarith : -τ ≤ τ) hχ
      (continuous_tent τ τ) hF₁ hF₁b
    obtain ⟨b1, b2, b3⟩ := setIntegral_rect_integral_swap (by linarith : -h₁ ≤ h₂) hχ
      (continuous_tent h₁ h₂) hF₂ hF₂b
    have c1 (β : ℝ) : ∫ p in rect R, χ p.1 * F₁ p β =
        E (-h₁) β / h₁ + E h₂ β / h₂ - (1 / h₁ + 1 / h₂) * E 0 β := by
      have d1 := (hEi hm₁ β).div_const h₁
      have d2 := (hEi hm₂ β).div_const h₂
      have d3 := (hEi hm₀ β).const_mul (1 / h₁ + 1 / h₂)
      have e1 : ∫ p in rect R, χ p.1 * F₁ p β = ∫ p in rect R,
          ((χ p.1 * pairing u v p (p.1 + -h₁, p.2 + β) / h₁ +
            χ p.1 * pairing u v p (p.1 + h₂, p.2 + β) / h₂) -
            (1 / h₁ + 1 / h₂) * (χ p.1 * pairing u v p (p.1 + 0, p.2 + β))) := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        simp only [F₁, sub_eq_add_neg, add_zero]
        ring
      rw [e1]
      refine (integral_sub (d1.add d2) d3).trans ?_
      rw [integral_add' d1 d2, integral_div, integral_div, integral_const_mul]
    have c2 (x : ℝ) (hx : x ∈ Icc (-h₁) h₂) : ∫ p in rect R, χ p.1 * F₂ p x =
        (E x (-τ) + E x τ - 2 * E x 0) / τ := by
      have d1 := hEi hx (-τ)
      have d2 := hEi hx τ
      have d3 := (hEi hx 0).const_mul 2
      have e1 : ∫ p in rect R, χ p.1 * F₂ p x = ∫ p in rect R,
          ((χ p.1 * pairing u v p (p.1 + x, p.2 + -τ) +
            χ p.1 * pairing u v p (p.1 + x, p.2 + τ)) -
            2 * (χ p.1 * pairing u v p (p.1 + x, p.2 + 0))) / τ := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        simp only [F₂, sub_eq_add_neg, add_zero]
        ring
      rw [e1, integral_div]
      congr 1
      refine (integral_sub (d1.add d2) d3).trans ?_
      rw [integral_add' d1 d2, integral_const_mul]
    have c2' : ∫ x in -h₁..h₂, tent h₁ h₂ x * ∫ p in rect R, χ p.1 * F₂ p x =
        ∫ x in -h₁..h₂, tent h₁ h₂ x * ((E x (-τ) + E x τ - 2 * E x 0) / τ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by linarith)] at hx
      simp only [c2 x hx]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [c1] using a2
    · refine b2.congr fun x hx ↦ ?_
      rw [uIoc_of_le (by linarith)] at hx
      simp only [c2 x ⟨hx.1.le, hx.2⟩]
    · rw [← c2', ← b3]
      simp only [← c1]
      rw [← a3, ← integral_add a1 b1]
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_of_ae (h.ae_tent_pairing_nonpos hh₁ hh₂ hτ)] with p hp
      simp only [Pi.zero_apply]
      rw [← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (hχ0 _) hp
  have hE00 (x : ℝ) : E x 0 = ∫ p in rect R, χ p.1 * pairing u v p (p.1 + x, p.2) := by
    simp only [hE, add_zero]
  have hE0 (β : ℝ) (hβ : |β| ≤ 2 * π) : E 0 β ≤ I₀ := by
    have i1 := (h.integrable_mul_sq hχ (a := fun p ↦ p) measurable_id hS0).mono_measure hres
    have i2 := (h.integrable_mul_sq hχ (a := fun p ↦ (p.1, p.2 + β)) (S := S) (by fun_prop)
      hS0).mono_measure hres
    have h1 := integral_mono (hEi hm₀ β) ((i1.const_mul (1 / 2)).add (i2.const_mul (1 / 2)))
      fun p ↦ by
        have h2 := (abs_le.1 (h.abs_pairing_le p (p.1, p.2 + β))).2
        have h3 := hχ0 p.1
        have h4 : pairing u v p (p.1, p.2 + β) ≤
            1 / 2 * v p ^ 2 + 1 / 2 * v (p.1, p.2 + β) ^ 2 := by
          nlinarith [sq_nonneg (v p - v (p.1, p.2 + β))]
        have h5 := mul_le_mul_of_nonneg_left h4 h3
        simp only [Pi.add_apply, add_zero]
        linarith
    rw [integral_add' (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      h.setIntegral_mul_sq_shift_snd hχ hβ] at h1
    simp only [hE]
    linarith
  set C := (I₀ + Kx (-h₁)) / h₁ + (I₀ + Kx h₂) / h₂ with hC
  set X := E (-h₁) 0 / h₁ + E h₂ 0 / h₂ - (1 / h₁ + 1 / h₂) * I₀ with hX
  set Y := ∫ x in -h₁..h₂, tent h₁ h₂ x * (K₀ + Kx x) with hY
  have hC0 : 0 ≤ C := by
    have := hKx0 (-h₁)
    have := hKx0 h₂
    positivity
  have hYi : IntervalIntegrable (fun x ↦ tent h₁ h₂ x * (K₀ + Kx x)) volume (-h₁) h₂ := by
    have h1 := intervalIntegrable_mul_setIntegral_shift (a := -h₁) (b := h₂)
      hg.stronglyMeasurable_snd hgθ2 hχ hC₀ (continuous_tent h₁ h₂)
    have h2 := ((continuous_tent h₁ h₂).mul (continuous_const (y := K₀))).intervalIntegrable
      (μ := volume) (-h₁) h₂
    refine (h2.add h1).congr fun x _ ↦ ?_
    change tent h₁ h₂ x * K₀ + tent h₁ h₂ x * Kx x = tent h₁ h₂ x * (K₀ + Kx x)
    ring
  have hkey (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 2 * π) : X - τ / 2 * C ≤ Y / 2 := by
    obtain ⟨i1, i2, i3⟩ := hmain τ hτ
    have l1 : τ * (X - τ / 2 * C) ≤ ∫ β in -τ..τ, tent τ τ β *
        (E (-h₁) β / h₁ + E h₂ β / h₂ - (1 / h₁ + 1 / h₂) * E 0 β) := by
      calc τ * (X - τ / 2 * C) = ∫ β in -τ..τ, tent τ τ β * (X - τ / 2 * C) := by
            rw [intervalIntegral.integral_mul_const, integral_tent hτ hτ]
            ring
        _ ≤ _ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (((continuous_tent τ τ).mul continuous_const).intervalIntegrable _ _) i1
              fun β hβ ↦ mul_le_mul_of_nonneg_left ?_ (tent_nonneg _ _ _)
            have hβ' : |β| ≤ τ := abs_le.2 hβ
            have k1 := h.setIntegral_mul_pairing_sub_le hR hg hχ hχ0 hχs hx₁ hτ hτ' hβ'
            have k2 := h.setIntegral_mul_pairing_sub_le hR hg hχ hχ0 hχs hx₂ hτ hτ' hβ'
            rw [← hE00] at k1 k2
            have k3 := hE0 β (hβ'.trans hτ')
            have k1' : (E (-h₁) 0 - τ / 2 * (I₀ + Kx (-h₁))) / h₁ ≤ E (-h₁) β / h₁ :=
              div_le_div_of_nonneg_right k1 hh₁.le
            have k2' : (E h₂ 0 - τ / 2 * (I₀ + Kx h₂)) / h₂ ≤ E h₂ β / h₂ :=
              div_le_div_of_nonneg_right k2 hh₂.le
            have k3' : (1 / h₁ + 1 / h₂) * E 0 β ≤ (1 / h₁ + 1 / h₂) * I₀ :=
              mul_le_mul_of_nonneg_left k3 (by positivity)
            have e1 : X - τ / 2 * C = (E (-h₁) 0 - τ / 2 * (I₀ + Kx (-h₁))) / h₁ +
                (E h₂ 0 - τ / 2 * (I₀ + Kx h₂)) / h₂ - (1 / h₁ + 1 / h₂) * I₀ := by
              rw [hX, hC]
              ring
            rw [e1]
            linarith
    have l2 : -(τ / 2) * Y ≤ ∫ x in -h₁..h₂, tent h₁ h₂ x *
        ((E x (-τ) + E x τ - 2 * E x 0) / τ) := by
      rw [hY, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (hYi.const_mul _) i2 fun x hx ↦ ?_
      have k1 := h.two_mul_setIntegral_mul_pairing_sub_le hR hg hχ hχ0 hχs (hxI hx) hτ hτ'
      rw [← hE00] at k1
      have k1' : 2 * E x 0 - E x (-τ) - E x τ ≤ τ ^ 2 / 2 * (K₀ + Kx x) := by
        simpa only [hE, ← sub_eq_add_neg] using k1
      have k2 : -(τ / 2) * (K₀ + Kx x) ≤ (E x (-τ) + E x τ - 2 * E x 0) / τ := by
        rw [le_div_iff₀ hτ]
        nlinarith
      calc -(τ / 2) * (tent h₁ h₂ x * (K₀ + Kx x)) =
            tent h₁ h₂ x * (-(τ / 2) * (K₀ + Kx x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left k2 (tent_nonneg _ _ _)
    have l3 : τ * (X - τ / 2 * C - Y / 2) ≤ 0 := by linarith
    have l4 := nonpos_of_mul_nonpos_right l3 hτ
    linarith
  have hXY : X ≤ Y / 2 := by
    by_contra! hlt
    set d := X - Y / 2 with hd
    have hd0 : 0 < d := by linarith
    have hτ0 : 0 < min (2 * π) (d / (C + 1)) := by positivity
    have h1 := hkey _ hτ0 (min_le_left _ _)
    have h2 : min (2 * π) (d / (C + 1)) / 2 * C ≤ d / 2 := by
      have h3 : min (2 * π) (d / (C + 1)) * C ≤ d / (C + 1) * C :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
      have h4 : d / (C + 1) * C ≤ d := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith
  -- the pairings in terms of the energies in the first variable
  have hform {x : ℝ} (hx : x ∈ Icc (-h₁) h₂) : 2 * E x 0 =
      I₀ + (∫ p in rect R, χ (p.1 - x) * v p ^ 2) -
        ∫ p in rect R, χ p.1 * distSq u v p (p.1 + x, p.2) := by
    have i1 := (h.integrable_mul_sq hχ (a := fun p ↦ p) measurable_id hS0).mono_measure hres
    have i2 := (h.integrable_mul_sq hχ (a := fun p ↦ (p.1 + x, p.2)) (S := S) (by fun_prop)
      (hSx hx)).mono_measure hres
    have i3 := (h.integrable_mul_distSq hχ (a := fun p ↦ p) (b := fun p ↦ (p.1 + x, p.2))
      measurable_id (by fun_prop) hS0 (hSx hx)).mono_measure hres
    rw [← setIntegral_rect_shift_fst hχs (fun p ↦ v p ^ 2) (hxI hx), hI₀, hE00,
      ← integral_const_mul]
    have e1 := (integral_sub (i1.add i2) i3).symm
    rw [integral_add' i1 i2] at e1
    rw [e1]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply, distSq_eq]
    ring
  have f1 := hform hm₁
  have f2 := hform hm₂
  simp only [sub_neg_eq_add] at f1
  have g1 := h.setIntegral_mul_distSq_fst_sub_le hR hg hχ hχ0 hχs hh₁.le hh₁'
  have g2 := h.setIntegral_mul_distSq_fst_le hR hg hχ hχ0 hχs hh₂.le hh₂'
  simp only [← sub_eq_add_neg] at f1
  set Ia := ∫ p in rect R, χ (p.1 + h₁) * v p ^ 2
  set Ib := ∫ p in rect R, χ (p.1 - h₂) * v p ^ 2
  set δa := ∫ p in rect R, χ p.1 * distSq u v p (p.1 - h₁, p.2)
  set δb := ∫ p in rect R, χ p.1 * distSq u v p (p.1 + h₂, p.2)
  set A₁ := ∫ r in 0..h₁, ∫ p in rect R, χ (p.1 + r) * gs p ^ 2
  set A₂ := ∫ r in 0..h₂, ∫ p in rect R, χ (p.1 - r) * gs p ^ 2
  have g1' : δa / h₁ ≤ A₁ := by
    rw [div_le_iff₀ hh₁]
    linarith
  have g2' : δb / h₂ ≤ A₂ := by
    rw [div_le_iff₀ hh₂]
    linarith
  have e1 : 2 * X = (Ia - I₀) / h₁ - δa / h₁ + ((Ib - I₀) / h₂ - δb / h₂) := by
    have e2 : 2 * X = 2 * E (-h₁) 0 / h₁ + 2 * E h₂ 0 / h₂ - 2 * (1 / h₁ + 1 / h₂) * I₀ := by
      rw [hX]
      ring
    rw [e2, f1, f2]
    ring
  linarith

end IsSubharmonicStarMap

end ValueDistribution
