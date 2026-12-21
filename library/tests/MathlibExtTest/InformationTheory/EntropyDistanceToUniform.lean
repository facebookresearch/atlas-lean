/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EntropyDistanceToUniform

/-! # Tests for the entropy bound from statistical distance to uniform -/

open InformationTheory MeasureTheory
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal

private theorem uniform_four_entropy :
    shannonEntropy (PMF.uniformFintype (Fin 4 → Bool)) = 4 := by
  let q := PMF.uniformFintype (Fin 4 → Bool)
  have hsurprisal (x : Fin 4 → Bool) : surprisal (q x) = ENNReal.ofReal 4 := by
    have hmass : (q x).toReal = ((2 : ℝ) ^ 4)⁻¹ := by norm_num [q]
    have hne : q x ≠ 0 := by
      intro h
      rw [h, ENNReal.toReal_zero] at hmass
      norm_num at hmass
    rw [surprisal_of_ne_zero hne, hmass, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have h : ENNReal.ofReal (shannonEntropy q) = ENNReal.ofReal 4 := calc
    _ = crossEntropy q q := by
      rw [crossEntropy_eq_shannonEntropy_add_klDiv, klDiv_self, ENNReal.zero_div, add_zero]
    _ = ∫⁻ x, surprisal (q x) ∂q.toMeasure := (lintegral_surprisal q q).symm
    _ = _ := by simp only [hsurprisal, lintegral_const, measure_univ, mul_one]
  simpa only [ENNReal.toReal_ofReal (shannonEntropy_nonneg q),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)] using congrArg ENNReal.toReal h

-- Compute both bounds independently on the uniform law on sixteen strings.
example :
    let q := PMF.uniformFintype (Fin 4 → Bool)
    let δ := totalVariationDist q.toMeasure q.toMeasure
    (4 - 1 : ℝ) * (1 - 2 * δ) ≤ shannonEntropy q ∧
      δ ≤ 1 / (4 : ℝ) ^ 2 ∧ (4 - 2 : ℝ) ≤ shannonEntropy q := by
  dsimp only
  rw [totalVariationDist_self, uniform_four_entropy]
  norm_num

-- A point mass on one bit has zero entropy, and the sharp lower bound is zero.
example :
    let p := PMF.pure (fun _ : Fin 1 ↦ false)
    let q := PMF.uniformFintype (Fin 1 → Bool)
    let δ := totalVariationDist p.toMeasure q.toMeasure
    shannonEntropy p = (1 - 1 : ℝ) * (1 - 2 * δ) := by
  dsimp only
  rw [shannonEntropy_pure, sub_self, zero_mul]

-- At zero bits, the uniform law is a point mass and the real lower bound is −1.
example :
    let q := PMF.uniformFintype (Fin 0 → Bool)
    let δ := totalVariationDist q.toMeasure q.toMeasure
    (0 - 1 : ℝ) * (1 - 2 * δ) = -1 ∧ -1 ≤ shannonEntropy q := by
  dsimp only
  have hq : PMF.uniformFintype (Fin 0 → Bool) = PMF.pure (fun _ : Fin 0 ↦ false) := by
    classical
    ext x
    have hx : x = (fun _ : Fin 0 ↦ false) := Subsingleton.elim _ _
    subst x
    simp
  rw [totalVariationDist_self, hq, shannonEntropy_pure]
  norm_num

-- A client obtains the original four-bit consequence from the public theorem.
example : (2 : ℝ) ≤ shannonEntropy (PMF.uniformFintype (Fin 4 → Bool)) := by
  let q := PMF.uniformFintype (Fin 4 → Bool)
  have hδ : totalVariationDist q.toMeasure q.toMeasure ≤ 1 / (4 : ℝ) ^ 2 := by
    rw [totalVariationDist_self]
    norm_num
  convert (shannonEntropy_lower_bound_of_distance_to_uniform 4 q).2 (by decide) hδ using 1
  norm_num
