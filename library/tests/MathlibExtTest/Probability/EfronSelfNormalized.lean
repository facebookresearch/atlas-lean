/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EfronSelfNormalized
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Tests for Efron's self-normalized inequality

* Centred Gaussian coordinates satisfy the product-measure form.
* For summands `±1` the sum of squares is `n`, so the bound reads `P(S > x √n) ≤ exp (-x² / 2)`.
* Applied to `X` and to `-X`, the inequality gives the two-sided bound
  `P(|S| > x √(∑ Xᵢ²)) ≤ 2 exp (-x² / 2)`.
-/

namespace MathlibExtTest.Probability.EfronSelfNormalized

open MeasureTheory ProbabilityTheory Real

-- Test section: centred Gaussian coordinates.
example (n : ℕ) (v : NNReal) {x : ℝ} (hx : 0 ≤ x) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v).real
      {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) < ∑ i, y i} ≤ exp (-(x ^ 2 / 2)) :=
  measureReal_pi_mul_sqrt_sum_sq_lt_sum_le _
    (fun _ ↦ by rw [gaussianReal_map_neg, neg_zero]) hx

-- Test section: summands `±1`, for which the sum of squares is `n`.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, (μ.map (X i)).map (fun x ↦ -x) = μ.map (X i))
    (hpm : ∀ i ω, X i ω = 1 ∨ X i ω = -1) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | x * Real.sqrt n < ∑ i, X i ω} ≤ exp (-(x ^ 2 / 2)) := by
  have hsq : ∀ ω, ∑ i, X i ω ^ 2 = n := fun ω ↦ by
    have h1 : ∀ i, X i ω ^ 2 = 1 := fun i ↦ by rcases hpm i ω with h | h <;> simp [h]
    simp [h1]
  have h := measureReal_mul_sqrt_sum_sq_lt_sum_le hX hind hsymm hx
  simpa only [hsq] using h

-- Test section: the two-sided bound, from `X` and `-X`.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsymm : ∀ i, (μ.map (X i)).map (fun x ↦ -x) = μ.map (X i)) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | x * Real.sqrt (∑ i, X i ω ^ 2) < |∑ i, X i ω|} ≤ 2 * exp (-(x ^ 2 / 2)) := by
  set Y : Fin n → Ω → ℝ := fun i ω ↦ -X i ω with hY
  have hYm : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (hX i).neg.aemeasurable
  have hYind : iIndepFun Y μ := hind.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  have hYlaw : ∀ i, μ.map (Y i) = μ.map (X i) := fun i ↦ by
    rw [show Y i = (fun x ↦ -x) ∘ X i from rfl, ← Measure.map_map measurable_neg (hX i), hsymm i]
  have hYsymm : ∀ i, (μ.map (Y i)).map (fun x ↦ -x) = μ.map (Y i) := fun i ↦ by
    rw [hYlaw i, hsymm i]
  have h₁ := measureReal_mul_sqrt_sum_sq_lt_sum_le (fun i ↦ (hX i).aemeasurable) hind hsymm hx
  have h₂ := measureReal_mul_sqrt_sum_sq_lt_sum_le hYm hYind hYsymm hx
  have hsub : {ω | x * Real.sqrt (∑ i, X i ω ^ 2) < |∑ i, X i ω|} ⊆
      {ω | x * Real.sqrt (∑ i, X i ω ^ 2) < ∑ i, X i ω} ∪
        {ω | x * Real.sqrt (∑ i, Y i ω ^ 2) < ∑ i, Y i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, hY, neg_sq, Finset.sum_neg_distrib] at hω ⊢
    rcases lt_abs.1 hω with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc μ.real {ω | x * Real.sqrt (∑ i, X i ω ^ 2) < |∑ i, X i ω|}
      ≤ μ.real ({ω | x * Real.sqrt (∑ i, X i ω ^ 2) < ∑ i, X i ω} ∪
          {ω | x * Real.sqrt (∑ i, Y i ω ^ 2) < ∑ i, Y i ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | x * Real.sqrt (∑ i, X i ω ^ 2) < ∑ i, X i ω} +
          μ.real {ω | x * Real.sqrt (∑ i, Y i ω ^ 2) < ∑ i, Y i ω} := measureReal_union_le _ _
    _ ≤ 2 * exp (-(x ^ 2 / 2)) := by linarith

end MathlibExtTest.Probability.EfronSelfNormalized
