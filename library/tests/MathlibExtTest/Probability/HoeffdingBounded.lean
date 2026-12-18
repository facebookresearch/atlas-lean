/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HoeffdingBounded

open MeasureTheory ProbabilityTheory Real

namespace MathlibExt.Probability.HoeffdingBounded

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Bach's Proposition 1.2: variables in `[0, 1]` give the exponent `-2 n t²`.
example {n : ℕ} {Z : Fin n → Ω → ℝ} (h_indep : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ) (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (1 / n : ℝ) * ∑ i, Z i ω - (1 / n : ℝ) * ∑ i, μ[Z i]} ≤
      exp (-2 * n * t ^ 2) := by
  simpa using measureReal_avg_sub_ge_le h_indep hmeas hZ ht

-- The lower tail for variables in `[0, 1]`.
example {n : ℕ} {Z : Fin n → Ω → ℝ} (h_indep : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ) (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (1 / n : ℝ) * ∑ i, Z i ω - (1 / n : ℝ) * ∑ i, μ[Z i] ≤ -t} ≤
      exp (-2 * n * t ^ 2) := by
  simpa using measureReal_avg_sub_le_neg_le h_indep hmeas hZ ht

-- Bach's Corollary 1.1: the two-sided bound for variables in `[0, 1]`.
example {n : ℕ} {Z : Fin n → Ω → ℝ} (h_indep : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ) (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / n : ℝ) * ∑ i, Z i ω - (1 / n : ℝ) * ∑ i, μ[Z i]|} ≤
      2 * exp (-2 * n * t ^ 2) := by
  simpa using measureReal_abs_avg_sub_ge_le h_indep hmeas hZ ht

-- Two variables at `t = 1/2`: the two-sided bound is `2 e⁻¹`, which is below `1`.
example {Z : Fin 2 → Ω → ℝ} (h_indep : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ) (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) * ∑ i, Z i ω - (1 / 2 : ℝ) * ∑ i, μ[Z i]|} ≤
      2 * exp (-1) ∧ 2 * exp (-1) < 1 := by
  refine ⟨?_, ?_⟩
  · have h := measureReal_abs_avg_sub_ge_le h_indep hmeas hZ (t := 1 / 2) (by norm_num)
    norm_num at h ⊢
    exact h
  · have h : (1 : ℝ) + 1 < exp 1 := add_one_lt_exp (by norm_num)
    rw [exp_neg, mul_inv_lt_iff₀ (exp_pos 1)]
    linarith

end MathlibExt.Probability.HoeffdingBounded
