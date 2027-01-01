/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Concentration.SubgaussianMaximum

/-!
# Tests for the maximum of sub-Gaussian variables

* One variable: `log 1 = 0`, so the expected maximum is at most `0`.
* Two variables: the expected maximum is at most `√(2 c log 2)`, and the tail at `u` is at most
  `2 exp (-u² / (2 c))`.
* Parameter `0`: for the zero variables the bounds read `E[max] ≤ 0` and the tail is at most `1`.
* The absolute values of two variables: the bound is `√(2 c log 4)`.
-/

namespace MathlibExtTest.Probability.Concentration.SubgaussianMaximum

open MathlibExt.Probability.SubgaussianMaximum MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {c : ℝ≥0}

example {X : Unit → Ω → ℝ} (hX : ∀ i, HasSubgaussianMGF (X i) c μ) :
    ∫ ω, ⨆ i, X i ω ∂μ ≤ 0 := by
  simpa using integral_iSup_le hX

example {X : Bool → Ω → ℝ} (hX : ∀ i, HasSubgaussianMGF (X i) c μ) :
    ∫ ω, ⨆ i, X i ω ∂μ ≤ √(2 * c * log 2) := by
  simpa using integral_iSup_le hX

example {X : Bool → Ω → ℝ} (hX : ∀ i, HasSubgaussianMGF (X i) c μ) (u : ℝ) (hu : 0 ≤ u) :
    μ.real {ω | u ≤ ⨆ i, X i ω} ≤ 2 * exp (-u ^ 2 / (2 * c)) := by
  simpa using (measureReal_le_iSup_le hX).1 u hu

example : ∫ _, ⨆ _i : Bool, (0 : ℝ) ∂μ ≤ 0 := by
  have h := integral_iSup_le (X := fun (_ : Bool) (_ : Ω) ↦ (0 : ℝ)) (μ := μ)
    fun _ ↦ HasSubgaussianMGF.fun_zero
  simp only [NNReal.coe_zero, mul_zero, zero_mul, sqrt_zero] at h
  exact h

example (t : ℝ) (ht : 0 ≤ t) :
    μ.real {_ω | t ≤ ⨆ _i : Bool, (0 : ℝ)} ≤ 1 := by
  have h := (measureReal_le_iSup_le (X := fun (_ : Bool) (_ : Ω) ↦ (0 : ℝ)) (μ := μ)
    fun _ ↦ HasSubgaussianMGF.fun_zero).2 t ht
  simp only [NNReal.coe_zero, mul_zero, zero_mul, sqrt_zero, zero_add, div_zero, exp_zero] at h
  exact h

example {X : Bool → Ω → ℝ} (hX : ∀ i, HasSubgaussianMGF (X i) c μ) :
    ∫ ω, ⨆ i, |X i ω| ∂μ ≤ √(2 * c * log 4) := by
  have h := integral_iSup_abs_le hX
  rwa [Fintype.card_bool, show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num] at h

end MathlibExtTest.Probability.Concentration.SubgaussianMaximum
