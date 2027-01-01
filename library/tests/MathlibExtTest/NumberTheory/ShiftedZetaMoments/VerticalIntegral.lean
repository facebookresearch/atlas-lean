/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.VerticalIntegral
import Mathlib.Tactic.NormNum

/-! # Vertical integrals for a constant numerator and a linear numerator -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open Complex MathlibExt.NumberTheory.ShiftedZetaMoments

example (R : ℝ) (hR : 0 ≤ R) : ‖vertical R 1 (fun _ => 1)‖ ≤ Real.pi := by
  have h := norm_vertical_le (a := 1) (f := fun _ => 1) (A := 1) (B := 0) hR
    (d := 1) one_pos zero_le_one le_rfl (by
      intro y _
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp [pow_two, add_comm])
  simpa using h

example : ‖vertical 1 1 id - 2 * Real.pi‖ ≤ 8 + ‖vertical 1 (-1) id‖ := by
  have hb (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (y : ℝ) (hy : |y| = 1) :
      ‖id ((x : ℂ) + y * I)‖ ≤ 2 := by
    have h := norm_add_le (x : ℂ) (y * I)
    simp [hy] at h
    simp only [id]
    linarith [abs_le.mpr hx]
  have h := vertical_deriv_bound (f := id) (by norm_num) (by norm_num) one_pos
    isOpen_univ (Set.subset_univ _) differentiable_id.differentiableOn hb
  norm_num at h
  exact h

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
