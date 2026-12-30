/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Regression.Expectile
import CSLibExt.MachineLearning.Regression.OptimalPredictors
import Mathlib.Tactic

/-!
# Tests for expectiles

* A point mass at `c` has every expectile equal to `c`.
* The two-point law with mass `1/2` at `0` and at `1` has `τ`-expectile `τ`.
* At `τ = 1/2` the asymmetric squared loss is half the squared loss of the Bayes estimators for
  squared and absolute loss.
-/

open MeasureTheory Cslib.MachineLearning.Expectile Cslib.MachineLearning.OptimalPredictors
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Regression.Expectile

/-- A point mass at `c` has every expectile equal to `c`. -/
example (c : ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : expectile (Measure.dirac c) τ = c := by
  have hν : Integrable id (Measure.dirac c) := integrable_dirac (by simp)
  refine ((expectile_spec (Measure.dirac c) hν h0 h1).1.2 c ?_).symm
  simp

/-- The two-point law with mass `1/2` at `0` and at `1` has `τ`-expectile `τ`. -/
example {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    expectile ((2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1) τ = τ := by
  set ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hint : ∀ f : ℝ → ℝ, Integrable f ν := fun f =>
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have hval : ∀ f : ℝ → ℝ, ∫ θ, f θ ∂ν = 2⁻¹ * f 0 + 2⁻¹ * f 1 := fun f => by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp
  refine ((expectile_spec ν (hint id) h0 h1).1.2 τ ?_).symm
  rw [hval, hval]
  simp only [zero_sub, sub_zero]
  rw [max_eq_right (by linarith : -τ ≤ 0), max_eq_left (by linarith : 0 ≤ 1 - τ),
    max_eq_left h0.le, max_eq_right (by linarith : τ - 1 ≤ 0)]
  ring

/-- At `τ = 1/2` the asymmetric squared loss is half the squared loss. -/
example (θ y : ℝ) : expectileLoss (1 / 2) θ y = ENNReal.ofReal (1 / 2) * sqLoss θ y := by
  rw [expectileLoss, sqLoss, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  split_ifs <;> ring

end CSLibExtTest.MachineLearning.Regression.Expectile
