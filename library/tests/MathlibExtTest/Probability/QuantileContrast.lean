/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.QuantileContrast
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-! # Boundary and sign tests for the paired quantile integral -/

@[expose] public section

open MeasureTheory ProbabilityTheory

private theorem paired_id : pairedQuantileIntegral (fun t ↦ t) = 1 / 4 := by
  unfold pairedQuantileIntegral
  calc
    _ = ∫ t in (0 : ℝ)..(1 / 2), 1 - 2 * t := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by
      have hi : IntervalIntegrable (fun t : ℝ ↦ 2 * t) volume 0 (1 / 2) :=
        (continuous_const.mul continuous_id).intervalIntegrable ..
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) intervalIntegrable_const hi,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      norm_num

-- A negative slope profile has the opposite sign; the statistic is not an absolute value.
example : pairedQuantileIntegral (fun t ↦ 3 + (-2) * t) = -(1 / 2) := by
  rw [pairedQuantileIntegral_affine 3 (-2) (fun t ↦ t), paired_id]
  norm_num

-- A large artificial value at an excluded endpoint does not alter the integral.
example : pairedQuantileIntegral (fun t ↦ if t = 1 then 100 else t) = 1 / 4 := by
  rw [← paired_id]
  apply pairedQuantileIntegral_congr
  intro t ht
  exact ite_eq_right ht.2.ne

-- An atomic law has a finite first moment; the bridge does not require a strictly
-- increasing quantile or a density.
example (c : ℝ) : IntervalIntegrable
    (fun t ↦ cdfQuantile (Measure.dirac c) (1 - t) - cdfQuantile (Measure.dirac c) t)
    volume 0 (1 / 2) :=
  intervalIntegrable_cdfQuantile_gap_of_integrable ⟨Measure.dirac c, inferInstance⟩
    (integrable_dirac (by finiteness))

example (c : ℝ) : pairedQuantileIntegral (fun _ ↦ c) = 0 := by
  simp [pairedQuantileIntegral]
