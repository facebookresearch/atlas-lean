/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.MeanMedian
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for mean and median under Gaussian concentration

* The sign `X = ±1` of a fair coin has a Gaussian tail with `σ = 1` around `0`, which is also its
  mean. Item 1 bounds `E |X| = 1` by `√(2π)`, and item 2 places its median `1` within
  `√(2 log 4)` of `0`.
-/

namespace MathlibExtTest.Probability.Concentration.MeanMedian

open MeasureTheory ProbabilityTheory Real Set

-- A fair coin and its sign.
private noncomputable abbrev coin : Measure Bool :=
  (PMF.ofFintype (fun _ => 2⁻¹)
    (by simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])).toMeasure

private def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem coin_real_singleton (b : Bool) : coin.real {b} = 1 / 2 := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.ofFintype_apply]

private theorem coin_real_univ : coin.real (univ : Set Bool) = 1 := probReal_univ

private theorem integral_sign : ∫ b, sign b ∂coin = 0 := by
  rw [integral_fintype Integrable.of_finite]
  simp [sign, coin_real_singleton]

-- The tail of `|sign|`: probability `1` up to `1`, and `0` beyond.
private theorem tail_sign (t : ℝ) (ht : 0 < t) :
    coin.real {b | t ≤ |sign b - 0|} ≤ 2 * exp (-t ^ 2 / (2 * 1 ^ 2)) := by
  by_cases h : t ≤ 1
  · have hset : {b | t ≤ |sign b - 0|} = univ := by
      ext b
      cases b <;> simp [sign, h]
    rw [hset, coin_real_univ]
    have he : exp (-(1 : ℝ) / 2) ≤ exp (-t ^ 2 / (2 * 1 ^ 2)) :=
      exp_le_exp.2 (by nlinarith)
    have h2 : (1 : ℝ) / 2 ≤ exp (-(1 : ℝ) / 2) := by
      linarith [add_one_le_exp (-(1 : ℝ) / 2)]
    linarith
  · have hset : {b | t ≤ |sign b - 0|} = ∅ := by
      ext b
      cases b <;> simp [sign] <;> linarith
    rw [hset, measureReal_empty]
    positivity

private theorem aemeasurable_sign : AEMeasurable sign coin :=
  (measurable_of_countable sign).aemeasurable

-- Item 1 with `a = 0`: the sign is integrable and `E |sign| ≤ √(2π)`.
example : ∫ b, |sign b - 0| ∂coin ≤ 1 * √(2 * π) :=
  (((mean_median_of_gaussian_tail coin aemeasurable_sign one_pos).1 0 tail_sign)).2.2

-- Item 2 with `c = 0`: `1` is a median of the sign, so it lies within `√(2 log 4)` of `0`, the
-- mean of the sign.
example : |1 - ∫ b, sign b ∂coin| ≤ 1 * √(2 * log 4) := by
  have hmap : ∀ S : Set ℝ, MeasurableSet S → (coin.map sign).real S = coin.real (sign ⁻¹' S) :=
    fun S hS => by
      rw [Measure.real, Measure.map_apply (measurable_of_countable sign) hS, Measure.real]
  have hmed : IsMedian (coin.map sign) 1 := by
    refine ⟨?_, ?_⟩
    · have hset : sign ⁻¹' Iic 1 = univ := by
        ext b
        cases b <;> norm_num [sign]
      rw [hmap _ measurableSet_Iic, hset, coin_real_univ]
      norm_num
    · have hset : sign ⁻¹' Ici 1 = {true} := by
        ext b
        cases b <;> norm_num [sign]
      rw [hmap _ measurableSet_Ici, hset, coin_real_singleton]
  rw [integral_sign]
  exact (mean_median_of_gaussian_tail coin aemeasurable_sign one_pos).2 0 tail_sign 1 hmed

end MathlibExtTest.Probability.Concentration.MeanMedian
