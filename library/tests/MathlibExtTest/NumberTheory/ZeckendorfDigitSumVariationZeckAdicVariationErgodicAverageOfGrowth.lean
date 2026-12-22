/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationErgodicAverageOfGrowth

/-!
# Tests for ergodic averages of the Zeckendorf variation

The unbounded square `d ↦ d ^ 2` (growth exponent `2`) and a nonconstant bounded weight test
the three conclusions at several shifts, for an arbitrary invariant measure and for the unique
invariant measure of the Zeckendorf odometer.
-/

open MeasureTheory MetaMathlibExt

/-- The square, a function of polynomial growth with exponent `2` and constant `1`. -/
private def square (n : ℤ) : ℂ := (n : ℂ) ^ 2

private lemma square_growth (n : ℤ) :
    ‖square n‖ ≤ 1 * |(n : ℝ)| ^ (2 : ℝ) + ‖square 0‖ := by
  simp [square]

/-- A nonconstant bounded weight, of growth exponent `1`. -/
private def zeroWeight (n : ℤ) : ℂ := if n = 0 then 2 else 1

private lemma zeroWeight_growth (n : ℤ) :
    ‖zeroWeight n‖ ≤ 1 * |(n : ℝ)| ^ (1 : ℝ) + ‖zeroWeight 0‖ := by
  have h0 : ‖zeroWeight 0‖ = 2 := by simp [zeroWeight]
  have hn : ‖zeroWeight n‖ ≤ 2 := by
    unfold zeroWeight
    split_ifs <;> norm_num
  rw [h0, Real.rpow_one, one_mul]
  linarith [abs_nonneg (n : ℝ)]

/-- The square of the variation for the shift `3` is integrable. -/
example (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    Integrable (fun x => square (zeckAdicVariation 3 x)) μ :=
  (zeckAdicVariation_ergodic_average_of_growth μ hX hT (by norm_num) square
    (α := 2) (C := 1) (by norm_num) (by norm_num) square_growth).1

/-- The averages of `(s(n + 3) - s(n)) ^ 2` converge to the second moment of `Δ^{(3)}`. -/
example (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
      square (((Nat.zeckendorf (n + 3)).length : ℤ) - (Nat.zeckendorf n).length))
      Filter.atTop (nhds (∫ x, square (zeckAdicVariation 3 x) ∂μ)) :=
  (zeckAdicVariation_ergodic_average_of_growth μ hX hT (by norm_num) square
    (α := 2) (C := 1) (by norm_num) (by norm_num) square_growth).2.1

/-- The truncated second moments of `Δ^{(2)}` converge to the second moment. -/
example (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    Filter.Tendsto (fun k => ∫ x, square (zeckAdicTruncVariation 2 k x) ∂μ)
      Filter.atTop (nhds (∫ x, square (zeckAdicVariation 2 x) ∂μ)) :=
  (zeckAdicVariation_ergodic_average_of_growth μ hX hT (by norm_num) square
    (α := 2) (C := 1) (by norm_num) (by norm_num) square_growth).2.2

/-- For the unique invariant measure, the frequency-weighted averages of a bounded weight of the
variation for the shift `1` converge, and the truncated integrals converge to the same limit. -/
example : ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧
    Integrable (fun x => zeroWeight (zeckAdicVariation 1 x)) μ ∧
    Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
      zeroWeight (((Nat.zeckendorf (n + 1)).length : ℤ) - (Nat.zeckendorf n).length))
      Filter.atTop (nhds (∫ x, zeroWeight (zeckAdicVariation 1 x) ∂μ)) ∧
    Filter.Tendsto (fun k => ∫ x, zeroWeight (zeckAdicTruncVariation 1 k x) ∂μ)
      Filter.atTop (nhds (∫ x, zeroWeight (zeckAdicVariation 1 x) ∂μ)) := by
  obtain ⟨μ, ⟨hP, hX, hT⟩, -⟩ := zeckOdometer_uniquely_ergodic
  exact ⟨μ, hP, zeckAdicVariation_ergodic_average_of_growth μ hX hT le_rfl zeroWeight
    (α := 1) (C := 1) le_rfl (by norm_num) zeroWeight_growth⟩
