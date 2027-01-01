/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.StarMapComparison

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The Pohozaev identity for subharmonic star maps

For the height of a subharmonic star map, the difference of the integrals over a circle `s = const`
of the squares of the two weak partial derivatives does not depend on the circle, in weak form.
-/

public section

open Set MeasureTheory Real Filter Topology Function

namespace ValueDistribution

attribute [local instance] isFiniteMeasure_cylinder isFiniteMeasure_rect

-- The first moment of a tent function.
theorem integral_tent_mul_id {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    ∫ x in -h₁..h₂, tent h₁ h₂ x * x = (h₂ ^ 2 - h₁ ^ 2) / 6 := by
  have h := integral_tent_mul_deriv_two hh₁ hh₂ (φ := fun t ↦ t ^ 3 / 6) (φ' := fun t ↦ t ^ 2 / 2)
    (φ'' := fun t ↦ t) (fun t ↦ by
      have := (hasDerivAt_pow 3 t).div_const 6
      convert this using 1
      simp
      ring) (fun t ↦ by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1
      simp) continuous_id 0
  simp only [zero_add] at h
  rw [h]
  field_simp
  ring

-- A second-order Taylor bound.
theorem abs_sub_add_mul_le {χ χ' χ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s)
    (h2 : ∀ s, HasDerivAt χ' (χ'' s) s) {C : ℝ} (hC : ∀ s, |χ'' s| ≤ C) (s x : ℝ) :
    |χ (s - x) - χ s + x * χ' s| ≤ C * x ^ 2 := by
  have hlip : ∀ a b, |χ' b - χ' a| ≤ C * |b - a| := by
    intro a b
    have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := χ') (f' := χ'') (C := C) (fun t _ ↦ (h2 t).hasDerivWithinAt) (fun t _ ↦ hC t)
      (mem_univ a) (mem_univ b)
    simpa [Real.norm_eq_abs] using this
  have h3 := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ χ (s - t) + t * χ' s) (f' := fun t ↦ -χ' (s - t) + χ' s) (C := C * |x|)
    (fun t _ ↦ by
      have e1 : HasDerivAt (fun t ↦ χ (s - t)) (-χ' (s - t)) t := by
        simpa using (h1 (s - t)).comp_const_sub s t
      have e2 : HasDerivAt (fun t : ℝ ↦ t * χ' s) (χ' s) t := by
        simpa using (hasDerivAt_id t).mul_const (χ' s)
      exact (e1.add e2).hasDerivWithinAt)
    (fun t ht ↦ by
      have h4 := hlip (s - t) s
      have h5 : |s - (s - t)| ≤ |x| := by
        rw [sub_sub_cancel]
        rcases le_total 0 x with hx | hx
        · rw [uIcc_of_le hx] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg hx]
          exact ht.2
        · rw [uIcc_of_ge hx] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos hx]
          linarith [ht.1]
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      rw [Real.norm_eq_abs, show -χ' (s - t) + χ' s = χ' s - χ' (s - t) by ring]
      exact h4.trans (mul_le_mul_of_nonneg_left h5 hC0))
    left_mem_uIcc right_mem_uIcc
  simp only [sub_zero, zero_mul, add_zero, Real.norm_eq_abs] at h3
  rw [show χ (s - x) - χ s + x * χ' s = χ (s - x) + x * χ' s - χ s by ring]
  refine h3.trans (le_of_eq ?_)
  rw [mul_assoc, ← sq, sq_abs]

namespace IsSubharmonicStarMap

variable {B : Type*} {u : B → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}

-- Shifted integrals of a smooth test function, to second order.
theorem abs_setIntegral_shift_sub_le {R : ℝ} {g : ℝ × ℝ → ℝ}
    (hg2 : Integrable (fun p ↦ g p ^ 2) (volume.restrict (rect R)))
    {χ χ' χ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s)
    (h2 : ∀ s, HasDerivAt χ' (χ'' s) s) {C C₀ C₁ : ℝ} (hC : ∀ s, |χ'' s| ≤ C)
    (hC₀ : ∀ s, |χ s| ≤ C₀) (hC₁ : ∀ s, |χ' s| ≤ C₁) (x : ℝ) :
    |(∫ p in rect R, χ (p.1 - x) * g p ^ 2) - (∫ p in rect R, χ p.1 * g p ^ 2) +
        x * ∫ p in rect R, χ' p.1 * g p ^ 2| ≤ (C * ∫ p in rect R, g p ^ 2) * x ^ 2 := by
  have cχ : Continuous χ := continuous_iff_continuousAt.2 fun s ↦ (h1 s).continuousAt
  have cχ' : Continuous χ' := continuous_iff_continuousAt.2 fun s ↦ (h2 s).continuousAt
  have i1 : Integrable (fun p ↦ χ (p.1 - x) * g p ^ 2) (volume.restrict (rect R)) :=
    hg2.bdd_mul (c := C₀) ((cχ.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 - x))
      ).aestronglyMeasurable (Eventually.of_forall fun p ↦ hC₀ _)
  have i2 : Integrable (fun p ↦ χ p.1 * g p ^ 2) (volume.restrict (rect R)) :=
    hg2.bdd_mul (c := C₀) (cχ.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hC₀ _)
  have i3 : Integrable (fun p ↦ χ' p.1 * g p ^ 2) (volume.restrict (rect R)) :=
    hg2.bdd_mul (c := C₁) (cχ'.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hC₁ _)
  have e1 : (∫ p in rect R, χ (p.1 - x) * g p ^ 2) - (∫ p in rect R, χ p.1 * g p ^ 2) +
      x * ∫ p in rect R, χ' p.1 * g p ^ 2 =
      ∫ p in rect R, (χ (p.1 - x) - χ p.1 + x * χ' p.1) * g p ^ 2 := by
    rw [← integral_const_mul]
    have h3 := integral_add (i1.sub i2) (i3.const_mul x)
    rw [integral_sub' i1 i2] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  rw [e1, mul_assoc, mul_comm (∫ p in rect R, g p ^ 2), ← mul_assoc, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun p ↦ abs_nonneg _) (hg2.const_mul _)
    (Eventually.of_forall fun p ↦ ?_))
  simp only [abs_mul, abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (abs_sub_add_mul_le h1 h2 hC p.1 x) (sq_nonneg _)

-- A differentiable function vanishing for `|s| > a` has a derivative with the same property.
theorem deriv_eq_zero_of_forall_lt_abs {χ χ' : ℝ → ℝ} {a : ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s)
    (h0 : ∀ s, a < |s| → χ s = 0) (s : ℝ) (hs : a < |s|) : χ' s = 0 := by
  have h2 : χ =ᶠ[𝓝 s] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with t ht
    exact h0 t ht
  exact (h1 s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h2)

theorem exists_forall_abs_le_of_forall_lt_abs {χ : ℝ → ℝ} {a : ℝ} (hχ : Continuous χ)
    (h0 : ∀ s, a < |s| → χ s = 0) : ∃ C, 0 ≤ C ∧ ∀ s, |χ s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hχ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases hs : |s| ≤ a
  · exact (hC s (abs_le.1 hs)).trans (le_max_left _ _)
  · rw [h0 s (not_le.1 hs), abs_zero]
    exact le_max_right _ _

-- The outcome of the comparison inequality and of the energy inequality, for the tent function with
-- half-widths `h₁` and `h₂`.
theorem sub_mul_sq_sub_sq_le [Countable B] (h : IsSubharmonicStarMap u v) {R H : ℝ} (hR : 0 < R)
    {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {χ χ' χ'' : ℝ → ℝ}
    (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s) (hc : Continuous χ'')
    (hχ0 : ∀ s, 0 ≤ χ s) (hχs : ∀ s, R - H < |s| → χ s = 0) {C : ℝ} (hC : ∀ s, |χ'' s| ≤ C)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hh₁' : 2 * h₁ ≤ H) (hh₂' : h₂ < H) :
    ((∫ p in rect R, χ' p.1 * gs p ^ 2) - ∫ p in rect R, χ' p.1 * gθ p ^ 2) * (h₂ ^ 2 - h₁ ^ 2) ≤
      12 * (C * (∫ p in rect R, gs p ^ 2) + C * ∫ p in rect R, gθ p ^ 2) * (h₁ + h₂) ^ 3 := by
  have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ)) (rect_subset_cylinder R)
  have cχ : Continuous χ := continuous_iff_continuousAt.2 fun s ↦ (h1 s).continuousAt
  have cχ' : Continuous χ' := continuous_iff_continuousAt.2 fun s ↦ (h2 s).continuousAt
  have hχ's := deriv_eq_zero_of_forall_lt_abs h1 hχs
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_forall_abs_le_of_forall_lt_abs cχ hχs
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_abs_le_of_forall_lt_abs cχ' hχ's
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hgs2 : Integrable (fun p ↦ gs p ^ 2) (volume.restrict (rect R)) :=
    hg.memLp_fst.integrable_sq.mono_measure hres
  have hgθ2 : Integrable (fun p ↦ gθ p ^ 2) (volume.restrict (rect R)) :=
    hg.memLp_snd.integrable_sq.mono_measure hres
  have ct := continuous_tent h₁ h₂
  have hle : -h₁ ≤ h₂ := by linarith
  set A : ℝ → ℝ := fun x ↦ ∫ p in rect R, χ (p.1 - x) * gs p ^ 2 with hA
  set K : ℝ → ℝ := fun x ↦ ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2 with hK
  set A₀ := ∫ p in rect R, χ p.1 * gs p ^ 2 with hA₀
  set K₀ := ∫ p in rect R, χ p.1 * gθ p ^ 2 with hK₀
  set A' := ∫ p in rect R, χ' p.1 * gs p ^ 2 with hA'
  set K' := ∫ p in rect R, χ' p.1 * gθ p ^ 2 with hK'
  set Ca := C * ∫ p in rect R, gs p ^ 2 with hCa
  set Ck := C * ∫ p in rect R, gθ p ^ 2 with hCk
  have hCa0 : 0 ≤ Ca := mul_nonneg hC0 (integral_nonneg fun p ↦ sq_nonneg _)
  have hCk0 : 0 ≤ Ck := mul_nonneg hC0 (integral_nonneg fun p ↦ sq_nonneg _)
  -- integrability in the shift
  have iA := intervalIntegrable_mul_setIntegral_shift (a := -h₁) (b := h₂)
    hg.stronglyMeasurable_fst hgs2 cχ hC₀ ct
  have iK := intervalIntegrable_mul_setIntegral_shift (a := -h₁) (b := h₂)
    hg.stronglyMeasurable_snd hgθ2 cχ hC₀ ct
  have iA1 (a b : ℝ) : IntervalIntegrable A volume a b := by
    have := intervalIntegrable_mul_setIntegral_shift (a := a) (b := b)
      hg.stronglyMeasurable_fst hgs2 cχ hC₀ (continuous_const (y := (1 : ℝ)))
    simpa only [one_mul] using this
  -- (a) the averaged energy inequality
  set I₀ := ∫ p in rect R, χ p.1 * v p ^ 2 with hI₀
  set Ia := ∫ p in rect R, χ (p.1 + h₁) * v p ^ 2 with hIa
  set Ib := ∫ p in rect R, χ (p.1 - h₂) * v p ^ 2 with hIb
  have ha : 2 * ((∫ x in -h₁..h₂, tent h₁ h₂ x * A x) + ∫ x in -h₁..h₂, tent h₁ h₂ x * K x) ≤
      (Ia - I₀) / h₁ + (Ib - I₀) / h₂ := by
    obtain ⟨M, hM⟩ := h.bounded R
    have hvb (p : ℝ × ℝ) (hp : p ∈ rect R) : v p ^ 2 ≤ M ^ 2 := by
      have h3 := (le_abs_self _).trans (hM p.1 p.2 (abs_le.2 hp.1))
      exact pow_le_pow_left₀ (h.height_nonneg p) h3 2
    have hFb : ∀ p ∈ rect R, ∀ x ∈ Icc (-h₁) h₂, |χ'' (p.1 - x) * v p ^ 2| ≤ C * M ^ 2 := by
      intro p hp x _
      rw [abs_mul, abs_of_nonneg (sq_nonneg (v p))]
      exact mul_le_mul (hC _) (hvb p hp) (sq_nonneg _) hC0
    have hFm : Measurable (uncurry fun (p : ℝ × ℝ) (x : ℝ) ↦ χ'' (p.1 - x) * v p ^ 2) := by
      have a1 := hc.measurable
      have a2 := h.measurable_height
      simp only [uncurry_def]
      fun_prop
    obtain ⟨b1, b2, b3⟩ := setIntegral_rect_integral_swap (χ := fun _ ↦ 1)
      (F := fun p x ↦ χ'' (p.1 - x) * v p ^ 2) hle continuous_const ct hFm hFb
    simp only [one_mul] at b1 b2 b3
    have e1 : ∫ p in rect R, ∫ x in -h₁..h₂, tent h₁ h₂ x * (χ'' (p.1 - x) * v p ^ 2) =
        (Ia - I₀) / h₁ + (Ib - I₀) / h₂ := by
      have e2 (p : ℝ × ℝ) : ∫ x in -h₁..h₂, tent h₁ h₂ x * (χ'' (p.1 - x) * v p ^ 2) =
          χ (p.1 + h₁) * v p ^ 2 / h₁ + χ (p.1 - h₂) * v p ^ 2 / h₂ -
            (1 / h₁ + 1 / h₂) * (χ p.1 * v p ^ 2) := by
        have e3 := integral_tent_mul_deriv_two hh₁ hh₂ (φ := fun t ↦ χ (p.1 - t))
          (φ' := fun t ↦ -χ' (p.1 - t)) (φ'' := fun t ↦ χ'' (p.1 - t))
          (fun t ↦ by simpa using (h1 (p.1 - t)).comp_const_sub p.1 t)
          (fun t ↦ by simpa using ((h2 (p.1 - t)).comp_const_sub p.1 t).fun_neg)
          (hc.comp (by fun_prop)) 0
        simp only [zero_add, zero_sub, sub_neg_eq_add, sub_zero] at e3
        have e4 : ∀ x, tent h₁ h₂ x * (χ'' (p.1 - x) * v p ^ 2) =
            v p ^ 2 * (tent h₁ h₂ x * χ'' (p.1 - x)) := fun x ↦ by ring
        simp only [e4]
        rw [intervalIntegral.integral_const_mul, e3]
        ring
      simp only [e2]
      have hS0 (p : ℝ × ℝ) (hp : p ∈ cylinder R) : |p.1| ≤ R := abs_le.2 hp.1
      have j0 := (h.integrable_mul_sq cχ (a := fun p ↦ p) measurable_id hS0).mono_measure hres
      have hv2 : Integrable (fun p ↦ v p ^ 2) (volume.restrict (rect R)) := by
        have := (h.integrable_mul_sq (χ := fun _ ↦ 1) continuous_const (a := fun p ↦ p)
          measurable_id hS0).mono_measure hres
        simpa only [one_mul] using this
      have j1 : Integrable (fun p ↦ χ (p.1 + h₁) * v p ^ 2) (volume.restrict (rect R)) :=
        hv2.bdd_mul (c := C₀) ((cχ.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 + h₁))
          ).aestronglyMeasurable (Eventually.of_forall fun p ↦ hC₀ _)
      have j2 : Integrable (fun p ↦ χ (p.1 - h₂) * v p ^ 2) (volume.restrict (rect R)) :=
        hv2.bdd_mul (c := C₀) ((cχ.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 - h₂))
          ).aestronglyMeasurable (Eventually.of_forall fun p ↦ hC₀ _)
      have k1 := integral_sub ((j1.div_const h₁).add (j2.div_const h₂))
        (j0.const_mul (1 / h₁ + 1 / h₂))
      rw [integral_add' (j1.div_const h₁) (j2.div_const h₂), integral_div, integral_div,
        integral_const_mul] at k1
      refine k1.trans ?_
      ring
    rw [← e1, b3]
    rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (iA.const_mul 2) (iK.const_mul 2)]
    refine intervalIntegral.integral_mono_on hle ((iA.const_mul 2).add (iK.const_mul 2)) b2
      fun x hx ↦ ?_
    have hxH : |x| < H := by
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hxH' := abs_lt.1 hxH
    have z1 : R - H < |(-R) - x| := by
      rw [show -R - x = -(R + x) by ring, abs_neg]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have z2 : R - H < |R - x| := lt_of_lt_of_le (by linarith) (le_abs_self _)
    have h3 := hg.energy h.height_nonneg (fun s ↦ χ (s - x)) (fun s ↦ χ' (s - x))
      (fun s ↦ χ'' (s - x)) (fun s ↦ hχ0 _) (fun s ↦ (h1 (s - x)).comp_sub_const s x)
      (fun s ↦ (h2 (s - x)).comp_sub_const s x) (hc.comp (by fun_prop)) (hχs _ z1) (hχs _ z2)
      (hχ's _ z1) (hχ's _ z2)
    have h4 : ∫ p in rect R, χ (p.1 - x) * (gs p ^ 2 + gθ p ^ 2) = A x + K x := by
      rw [hA, hK]
      simp only
      rw [← integral_add]
      · refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        simp only
        ring
      · exact hgs2.bdd_mul (c := C₀) ((cχ.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 - x))
          ).aestronglyMeasurable (Eventually.of_forall fun p ↦ hC₀ _)
      · exact hgθ2.bdd_mul (c := C₀) ((cχ.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 - x))
          ).aestronglyMeasurable (Eventually.of_forall fun p ↦ hC₀ _)
    have h5 : A x + K x ≤ 1 / 2 * ∫ p in rect R, χ'' (p.1 - x) * v p ^ 2 := h4 ▸ h3
    have h6 := mul_le_mul_of_nonneg_left h5 (tent_nonneg h₁ h₂ x)
    linarith
  -- (b) the comparison inequality
  have hb := h.tent_comparison hR hg cχ hχ0 hχs hh₁ hh₂ hh₁' hh₂'.le
  have hS : ∫ x in -h₁..h₂, A x = (∫ r in 0..h₁, ∫ p in rect R, χ (p.1 + r) * gs p ^ 2) +
      ∫ r in 0..h₂, ∫ p in rect R, χ (p.1 - r) * gs p ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iA1 (-h₁) 0) (iA1 0 h₂)]
    congr 1
    have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := h₁) A
    rw [neg_zero] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [hA, sub_neg_eq_add]
  have hT : ∫ x in -h₁..h₂, tent h₁ h₂ x * (K₀ + ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2) =
      K₀ * ((h₁ + h₂) / 2) + ∫ x in -h₁..h₂, tent h₁ h₂ x * K x := by
    have h3 : ∀ x, tent h₁ h₂ x * (K₀ + ∫ p in rect R, χ (p.1 - x) * gθ p ^ 2) =
        K₀ * tent h₁ h₂ x + tent h₁ h₂ x * K x := fun x ↦ by
      simp only [hK]
      ring
    simp only [h3]
    rw [intervalIntegral.integral_add ((ct.intervalIntegrable _ _).const_mul _) iK,
      intervalIntegral.integral_const_mul, integral_tent hh₁ hh₂]
  rw [hT] at hb
  -- second-order expansions
  have hx2 {x : ℝ} (hx : x ∈ Icc (-h₁) h₂) : x ^ 2 ≤ (h₁ + h₂) ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hAx {x : ℝ} (hx : x ∈ Icc (-h₁) h₂) : |A x - A₀ + x * A'| ≤ Ca * (h₁ + h₂) ^ 2 :=
    (abs_setIntegral_shift_sub_le hgs2 h1 h2 hC hC₀ hC₁ x).trans
      (mul_le_mul_of_nonneg_left (hx2 hx) hCa0)
  have hKx {x : ℝ} (hx : x ∈ Icc (-h₁) h₂) : |K x - K₀ + x * K'| ≤ Ck * (h₁ + h₂) ^ 2 :=
    (abs_setIntegral_shift_sub_le hgθ2 h1 h2 hC hC₀ hC₁ x).trans
      (mul_le_mul_of_nonneg_left (hx2 hx) hCk0)
  have hlow (c c' δ : ℝ) : ∫ x in -h₁..h₂, tent h₁ h₂ x * (c - δ - x * c') =
      (c - δ) * ((h₁ + h₂) / 2) - c' * ((h₂ ^ 2 - h₁ ^ 2) / 6) := by
    have h3 : ∀ x, tent h₁ h₂ x * (c - δ - x * c') =
        (c - δ) * tent h₁ h₂ x - c' * (tent h₁ h₂ x * x) := fun x ↦ by ring
    have j1 : IntervalIntegrable (fun x ↦ (c - δ) * tent h₁ h₂ x) volume (-h₁) h₂ :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have j2 : IntervalIntegrable (fun x ↦ c' * (tent h₁ h₂ x * x)) volume (-h₁) h₂ :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    simp only [h3]
    rw [intervalIntegral.integral_sub j1 j2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_tent hh₁ hh₂, integral_tent_mul_id hh₁ hh₂]
  have hT1 : (A₀ - Ca * (h₁ + h₂) ^ 2) * ((h₁ + h₂) / 2) - A' * ((h₂ ^ 2 - h₁ ^ 2) / 6) ≤
      ∫ x in -h₁..h₂, tent h₁ h₂ x * A x := by
    rw [← hlow]
    refine intervalIntegral.integral_mono_on hle (Continuous.intervalIntegrable (by fun_prop) _ _)
      iA fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (tent_nonneg _ _ _)
    have := (abs_le.1 (hAx hx)).1
    linarith
  have hT2 : (K₀ - Ck * (h₁ + h₂) ^ 2) * ((h₁ + h₂) / 2) - K' * ((h₂ ^ 2 - h₁ ^ 2) / 6) ≤
      ∫ x in -h₁..h₂, tent h₁ h₂ x * K x := by
    rw [← hlow]
    refine intervalIntegral.integral_mono_on hle (Continuous.intervalIntegrable (by fun_prop) _ _)
      iK fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (tent_nonneg _ _ _)
    have := (abs_le.1 (hKx hx)).1
    linarith
  have hS1 : ∫ x in -h₁..h₂, A x ≤
      (A₀ + Ca * (h₁ + h₂) ^ 2) * (h₁ + h₂) - A' * ((h₂ ^ 2 - h₁ ^ 2) / 2) := by
    have h3 : ∫ x in -h₁..h₂, (A₀ + Ca * (h₁ + h₂) ^ 2 - A' * x) =
        (A₀ + Ca * (h₁ + h₂) ^ 2) * (h₁ + h₂) - A' * ((h₂ ^ 2 - h₁ ^ 2) / 2) := by
      have j1 : IntervalIntegrable (fun x ↦ A' * x) volume (-h₁) h₂ :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) j1,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    rw [← h3]
    refine intervalIntegral.integral_mono_on hle (iA1 _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx ↦ ?_
    have := (abs_le.1 (hAx hx)).2
    linarith
  have hsum : 0 < h₁ + h₂ := by linarith
  have hfin : (A' - K') * (h₂ ^ 2 - h₁ ^ 2) / 6 ≤
      2 * (Ca * (h₁ + h₂) ^ 2) * (h₁ + h₂) + Ck * (h₁ + h₂) ^ 2 * (h₁ + h₂) / 2 := by
    rw [hS] at hS1
    linarith
  have h7 : 0 ≤ Ck * (h₁ + h₂) ^ 3 := by positivity
  nlinarith

/-- **Pohozaev identity** for subharmonic star maps, in weak form. Let `gs` and `gθ` be the weak
partial derivatives of the height of a subharmonic star map with countably many rays, on the
cylinder `|s| ≤ R`. If `χ ≥ 0` is twice continuously differentiable and vanishes for `|s| > R - H`,
`H > 0`, then the integrals of `χ' s * gs ^ 2` and `χ' s * gθ ^ 2` over the cylinder agree. -/
theorem setIntegral_deriv_mul_sq_eq [Countable B] (h : IsSubharmonicStarMap u v) {R H : ℝ}
    (hR : 0 < R) (hH : 0 < H) {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ)
    {χ χ' χ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hc : Continuous χ'') (hχ0 : ∀ s, 0 ≤ χ s) (hχs : ∀ s, R - H < |s| → χ s = 0) :
    ∫ p in rect R, χ' p.1 * gs p ^ 2 = ∫ p in rect R, χ' p.1 * gθ p ^ 2 := by
  have hχ''s := deriv_eq_zero_of_forall_lt_abs h2 (deriv_eq_zero_of_forall_lt_abs h1 hχs)
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_le_of_forall_lt_abs hc hχ''s
  set d := (∫ p in rect R, χ' p.1 * gs p ^ 2) - ∫ p in rect R, χ' p.1 * gθ p ^ 2 with hd
  set D := 12 * (C * (∫ p in rect R, gs p ^ 2) + C * ∫ p in rect R, gθ p ^ 2) with hD
  have hD0 : 0 ≤ D := by
    have a1 : 0 ≤ ∫ p in rect R, gs p ^ 2 := integral_nonneg fun p ↦ sq_nonneg _
    have a2 : 0 ≤ ∫ p in rect R, gθ p ^ 2 := integral_nonneg fun p ↦ sq_nonneg _
    positivity
  have key (x : ℝ) (hx : 0 < x) (hx' : 4 * x ≤ H) : |d| ≤ 9 * D * x := by
    have a1 := h.sub_mul_sq_sub_sq_le hR hg h1 h2 hc hχ0 hχs hC (h₁ := x) (h₂ := 2 * x) hx
      (by linarith) (by linarith) (by linarith)
    have a2 := h.sub_mul_sq_sub_sq_le hR hg h1 h2 hc hχ0 hχs hC (h₁ := 2 * x) (h₂ := x)
      (by linarith) hx (by linarith) (by linarith)
    rw [← hd, ← hD] at a1 a2
    have hx2 : 0 < 3 * x ^ 2 := by positivity
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_right ?_ hx2
      linarith
    · refine le_of_mul_le_mul_right ?_ hx2
      linarith
  have h0 : |d| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hx : 0 < min (H / 4) (ε / (9 * D + 1)) := by positivity
    have a1 := key _ hx (by linarith [min_le_left (H / 4) (ε / (9 * D + 1))])
    have a2 : 9 * D * min (H / 4) (ε / (9 * D + 1)) ≤ 9 * D * (ε / (9 * D + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have a3 : 9 * D * (ε / (9 * D + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h3 := abs_nonpos_iff.1 h0
  linarith

end IsSubharmonicStarMap

end ValueDistribution
