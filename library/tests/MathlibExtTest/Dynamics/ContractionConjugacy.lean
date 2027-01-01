/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.ContractionConjugacy

/-!
# Tests for the conjugacy of contracting homeomorphisms
-/

@[expose] public section

namespace MathlibExtTest.Dynamics.ContractionConjugacy

open MathlibExt.Dynamics.ContractionConjugacy
open scoped NNReal

/-- The maps `x ↦ x / 2` and `x ↦ x / 2 + 1` of the real line are conjugate. -/
example : ∃ k : ℝ ≃ₜ ℝ, ∀ x, k ((1 / 2 : ℝ) * x) = (1 / 2 : ℝ) * k x + 1 := by
  let P : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (1 / 2) (by norm_num)
  let Q : ℝ ≃ₜ ℝ := P.trans (Homeomorph.addRight 1)
  have hK : (1 / 2 : ℝ≥0) < 1 := by rw [div_lt_one two_pos]; exact one_lt_two
  have hP : LipschitzWith (1 / 2) P := LipschitzWith.of_dist_le_mul fun x y => by
    change |1 / 2 * x - 1 / 2 * y| ≤ ((1 / 2 : ℝ≥0) : ℝ) * |x - y|
    rw [← mul_sub, abs_mul]
    norm_num
  have hQ : LipschitzWith (1 / 2) Q := LipschitzWith.of_dist_le_mul fun x y => by
    change dist (P x + 1) (P y + 1) ≤ _
    rw [dist_add_right]
    exact hP.dist_le_mul x y
  exact exists_homeomorph_conj_of_contracting P Q hK hP hQ (C := 1) fun x => by
    change ‖P x + 1 - P x‖ ≤ 1
    simp

end MathlibExtTest.Dynamics.ContractionConjugacy
