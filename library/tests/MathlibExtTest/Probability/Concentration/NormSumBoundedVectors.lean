/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.NormSumBoundedVectors

/-! # Tests for `MathlibExt.Probability.Concentration.NormSumBoundedVectors` -/

namespace MathlibExtTest.NormSumBoundedVectors

open MeasureTheory ProbabilityTheory ProbabilityTheory.BoundedVectors

open scoped NNReal ENNReal

-- Test section: the symmetric two-point law on `{-1, 1}`, a measure on the closed unit ball of
-- the real line with mean `0`, so the hypotheses of the theorem can be met.
noncomputable def rademacher : Measure (Metric.closedBall (0 : ℝ) ((1 : ℝ≥0) : ℝ)) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac ⟨1, by simp⟩ + Measure.dirac ⟨-1, by simp⟩)

instance : IsProbabilityMeasure rademacher :=
  ⟨by
    simp only [rademacher, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem integral_rademacher : ∫ z, (z : ℝ) ∂rademacher = 0 := by
  rw [rademacher, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp

-- Test section: `n` independent signs on the real line. Their sum has second moment at most `n`,
-- and exceeds `√n + t` with probability at most `exp (-t² / (2 n))`.
example (n : ℕ) :
    ∫ x, ‖∑ i, (x i : ℝ)‖ ^ 2 ∂Measure.pi (fun _ : Fin n => rademacher) ≤ n ∧
    ∀ t : ℝ, 0 ≤ t →
      (Measure.pi fun _ : Fin n => rademacher).real {x | √(n : ℝ) + t ≤ ‖∑ i, (x i : ℝ)‖} ≤
        Real.exp (-t ^ 2 / (2 * n)) := by
  simpa using norm_sum_concentration (b := fun _ : Fin n => 1)
    (μ := fun _ : Fin n => rademacher) fun _ => integral_rademacher

-- Test section: with no vectors the sum is `0`, and the tail bound reads `1` since `B = 0`.
example : ∀ t : ℝ, 0 ≤ t →
    (Measure.pi fun _ : Fin 0 => rademacher).real {x | √(0 : ℝ) + t ≤ ‖∑ i, (x i : ℝ)‖} ≤ 1 := by
  intro t ht
  have h := (norm_sum_concentration (b := fun _ : Fin 0 => 1)
    (μ := fun _ : Fin 0 => rademacher) fun _ => integral_rademacher).2 t ht
  simpa using h

end MathlibExtTest.NormSumBoundedVectors
