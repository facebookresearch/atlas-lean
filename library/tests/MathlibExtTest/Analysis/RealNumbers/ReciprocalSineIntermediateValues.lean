/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.ReciprocalSineIntermediateValues

/-! # One-sided extrema and permitted and forbidden values at zero -/

open Real Set

namespace ReciprocalSineIntermediateValuesTest

-- The extreme levels are attained, not merely approached, even within 1/1000 of zero.
example : (∃ x ∈ Ioo (0 : ℝ) (1 / 1000), sin x⁻¹ = 1) ∧
    ∃ x ∈ Ioo (-(1 / 1000) : ℝ) 0, sin x⁻¹ = -1 := by
  obtain ⟨hpos, hneg⟩ := image_sin_inv_on_each_side_of_zero (d := 1 / 1000) (by norm_num)
  constructor
  · change (1 : ℝ) ∈ (fun x : ℝ ↦ sin x⁻¹) '' Ioo 0 (1 / 1000)
    rw [hpos]; norm_num [mem_Icc]
  · change (-1 : ℝ) ∈ (fun x : ℝ ↦ sin x⁻¹) '' Ioo (-(1 / 1000)) 0
    rw [hneg]; norm_num [mem_Icc]

private noncomputable def filled (v x : ℝ) := if x = 0 then v else sin x⁻¹
private lemma away (v : ℝ) : ∀ x ≠ 0, filled v x = sin x⁻¹ := by
  intro x hx; simp [filled, hx]

-- Even assigning the upper extreme at the hole is allowed; a value below −1 is not.
example (a b : ℝ) (hab : a < b) :
    Ioo (filled 1 a) (filled 1 b) ∪ Ioo (filled 1 b) (filled 1 a) ⊆ filled 1 '' Ioo a b :=
  (intermediate_values_sin_inv_iff_value_at_zero (away 1)).mpr (by norm_num [filled, mem_Icc])
    a b hab

example : ¬ ∀ a b : ℝ, a < b →
    Ioo (filled (-2) a) (filled (-2) b) ∪ Ioo (filled (-2) b) (filled (-2) a) ⊆
      filled (-2) '' Ioo a b := by
  intro h
  have hn := (intermediate_values_sin_inv_iff_value_at_zero (away (-2))).mp h
  norm_num [filled, mem_Icc] at hn

-- The source interval can start at the discontinuity itself.
example : ∃ x ∈ Ioo (0 : ℝ) (π / 2)⁻¹, sin x⁻¹ = 1 / 2 := by
  apply exists_sin_inv_eq_of_strictly_between 0 _ (by positivity)
  left
  norm_num [sin_pi_div_two]

end ReciprocalSineIntermediateValuesTest
