/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.BoundedDifferencesMoment
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.ComputerScience.BoundedDifferencesMoment` -/

namespace MathlibExtTest.ComputerScience.BoundedDifferencesMoment

open MeasureTheory ProbabilityTheory

-- Test setup: three fair coins. The bias `1 / 2` as an element of the unit interval.
noncomputable def fairBias : unitInterval :=
  ⟨1 / 2, by rw [unitInterval]; exact Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

-- Test setup: the number of `true` coordinates, as a real number.
def countOnes : (Fin 3 → Bool) → ℝ := fun x => ∑ i, (if x i then (1 : ℝ) else 0)

theorem measurable_countOnes : Measurable countOnes := by
  show Measurable fun x : Fin 3 → Bool => ∑ i, (if x i then (1 : ℝ) else 0)
  apply Finset.measurable_sum
  intro i _
  exact (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
    (measurable_pi_apply i)

theorem countOnes_bounded_diff (x : Fin 3 → Bool) (i : Fin 3) (y : Bool) :
    |countOnes (Function.update x i y) - countOnes x| ≤ 1 := by
  have hsum : (∑ j, (if Function.update x i y j then (1 : ℝ) else 0))
      - (∑ j, (if x j then (1 : ℝ) else 0))
      = (if y then (1 : ℝ) else 0) - (if x i then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  show |(∑ j, (if Function.update x i y j then (1 : ℝ) else 0))
      - (∑ j, (if x j then (1 : ℝ) else 0))| ≤ 1
  rw [hsum]
  cases y <;> cases hxi : x i <;> simp

-- Test section: the moment bound at `p = 2` for three fair coins and the count function.
example : eLpNorm (fun x : Fin 3 → Bool => countOnes x
      - ∫ y, countOnes y ∂Measure.pi (fun _ : Fin 3 => bernoulliMeasure false true fairBias))
    (ENNReal.ofReal 2) (Measure.pi (fun _ : Fin 3 => bernoulliMeasure false true fairBias))
    ≤ ENNReal.ofReal (2 * Real.sqrt (((3 : ℕ) : ℝ) * 2) * 1) := by
  have : ∀ i, IsProbabilityMeasure
      ((fun _ : Fin 3 => bernoulliMeasure false true fairBias) i) := fun i => inferInstance
  exact eLpNorm_sub_integral_le_of_bounded_differences _ _ measurable_countOnes 1 (by norm_num)
    (fun x i y => countOnes_bounded_diff x i y) 2 (by norm_num)

-- Test section: the moment bound at `p = 3`, where `2 * √(3 * 3) * 1 = 6`.
example : eLpNorm (fun x : Fin 3 → Bool => countOnes x
      - ∫ y, countOnes y ∂Measure.pi (fun _ : Fin 3 => bernoulliMeasure false true fairBias))
    (ENNReal.ofReal 3) (Measure.pi (fun _ : Fin 3 => bernoulliMeasure false true fairBias))
    ≤ ENNReal.ofReal 6 := by
  have : ∀ i, IsProbabilityMeasure
      ((fun _ : Fin 3 => bernoulliMeasure false true fairBias) i) := fun i => inferInstance
  have h := eLpNorm_sub_integral_le_of_bounded_differences
    (μ := fun _ : Fin 3 => bernoulliMeasure false true fairBias) (f := countOnes)
    measurable_countOnes 1 (by norm_num) (fun x i y => countOnes_bounded_diff x i y) 3
    (by norm_num)
  have h9 : Real.sqrt (((3 : ℕ) : ℝ) * 3) = 3 := by
    rw [show (((3 : ℕ) : ℝ) * 3) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h61 : (2 : ℝ) * 3 * 1 = 6 := by norm_num
  rw [h9, h61] at h
  exact h

-- Test section: the centered `eLpNorm` is finite, a corollary of the bound.
example : eLpNorm (fun x : Fin 3 → Bool => countOnes x
      - ∫ y, countOnes y ∂Measure.pi (fun _ : Fin 3 => bernoulliMeasure false true fairBias))
    (ENNReal.ofReal 2) (Measure.pi (fun _ : Fin 3 => bernoulliMeasure false true fairBias))
    < ⊤ := by
  have : ∀ i, IsProbabilityMeasure
      ((fun _ : Fin 3 => bernoulliMeasure false true fairBias) i) := fun i => inferInstance
  have h := eLpNorm_sub_integral_le_of_bounded_differences
    (μ := fun _ : Fin 3 => bernoulliMeasure false true fairBias) (f := countOnes)
    measurable_countOnes 1 (by norm_num) (fun x i y => countOnes_bounded_diff x i y) 2
    (by norm_num)
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top

end MathlibExtTest.ComputerScience.BoundedDifferencesMoment
