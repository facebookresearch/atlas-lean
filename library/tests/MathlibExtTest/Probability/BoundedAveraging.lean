/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.BoundedAveraging
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory.BoundedAveraging Finset

-- Any split over the two points gives equality even when the event includes its boundary.
example (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let X : Bool → ℝ := fun b => if b then 1 else 1/4
    μ.real {b | X b ≤ 1/4} = (1 - ∫ b, X b ∂μ) / (1 - 1/4) := by
  intro X
  apply mass_eq_of_two_values (measurable_of_countable _) (by norm_num) (by norm_num)
  exact Filter.Eventually.of_forall fun b => by cases b <;> simp [X]

-- The absolute threshold may be zero and the random variable identically one.
example (μ : Measure Bool) [IsProbabilityMeasure μ] : μ.real {_x : Bool | (1 : ℝ) ≤ 0} = 0 := by
  have hh := mass_eq_of_two_values (μ := μ) (X := fun _ => (1 : ℝ)) measurable_const
    (t := 0) (by norm_num) (by norm_num) (Filter.Eventually.of_forall fun _ => Or.inr rfl)
  rw [integral_const, probReal_univ] at hh
  simpa using hh

-- The list `1, 0, 0` has mean `1/3`, so at least a sixth of its positions reach `1/6`.
example : (1 / 3 : ℝ) / 2 ≤
    ((univ.filter fun i : Fin 3 => (1 / 3 : ℝ) / 2 ≤ ![(1 : ℝ), 0, 0] i).card : ℝ) / 3 := by
  have h := fraction_ge_half_mean (n := 3) (by norm_num) ![(1 : ℝ), 0, 0]
    (by intro i; fin_cases i <;> simp)
  have hm : (∑ i, ![(1 : ℝ), 0, 0] i) / ((3 : ℕ) : ℝ) = 1 / 3 := by
    simp [Fin.sum_univ_three]
  dsimp only at h
  rw [hm] at h
  exact_mod_cast h

-- The relative cutoff at half the mean on a two-point law.
example (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let X : Bool → ℝ := fun b => if b then 1 else 1 / 4
    μ.real {b | X b ≤ 1 / 2 * ∫ b, X b ∂μ} ≤
      (1 - ∫ b, X b ∂μ) / (1 - 1 / 2 * ∫ b, X b ∂μ) := by
  intro X
  exact mass_le_mul_mean (measurable_of_countable _)
    (Filter.Eventually.of_forall fun b => by cases b <;> norm_num [X]) (by norm_num)

-- A negative absolute threshold: the lower event is empty, and the bound still applies.
example (μ : Measure Bool) [IsProbabilityMeasure μ] (X : Bool → ℝ)
    (h : ∀ b, X b ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {b | X b ≤ -1} ≤ (1 - ∫ b, X b ∂μ) / 2 := by
  have H := mass_le_threshold (μ := μ) (measurable_of_countable X)
    (Filter.Eventually.of_forall h) (t := -1) (by norm_num)
  norm_num at H
  exact H
