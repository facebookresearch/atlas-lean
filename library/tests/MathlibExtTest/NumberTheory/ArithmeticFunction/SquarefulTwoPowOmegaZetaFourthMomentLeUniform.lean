/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmegaZetaFourthMomentLeUniform

/-! # A common fourth-moment bound at both endpoints and inside the strip -/

open Complex

namespace MathlibExtTest.NumberTheory.ArithmeticFunction
namespace SquarefulTwoPowOmegaZetaFourthMomentLeUniform

example :
    ∃ C T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ σ ∈ ({1 / 2, 3 / 4, 1} : Set ℝ),
      ∫ t in (1 : ℝ)..T, ‖riemannZeta (σ + t * I)‖ ^ 4 ≤ C * T * Real.log T ^ 4 := by
  obtain ⟨C, T₀, h⟩ := MetaMathlibExt.zeta_fourth_moment_le_uniform
  refine ⟨C, max 2 T₀, le_max_left _ _, ?_⟩
  intro T hT σ hσ
  have ht : T₀ ≤ T := (le_max_right _ _).trans hT
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl
  · exact h (1 / 2) le_rfl (by norm_num) T ht
  · exact h (3 / 4) (by norm_num) (by norm_num) T ht
  · exact h 1 (by norm_num) le_rfl T ht

end SquarefulTwoPowOmegaZetaFourthMomentLeUniform
end MathlibExtTest.NumberTheory.ArithmeticFunction
