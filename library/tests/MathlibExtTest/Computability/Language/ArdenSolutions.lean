/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Computability.Language.ArdenSolutions

/-! # Both sides of the uniqueness criterion -/

open scoped Computability

namespace ArdenSolutionsTest

-- Every language solves the equation with coefficient the empty word and no forcing term.
example (L : Language Bool) : L = 1 * L + 0 := by simp

example : ¬ ∃! L : Language Bool, L = 1 * L + 0 := by
  rw [Language.existsUnique_ardenSolution_iff]
  simp
  intro h
  exact Language.notMem_zero ([] : List Bool) (h ▸ Set.mem_univ _)

-- A coefficient containing the empty word can still have a unique solution.
example (A : Language Bool) : ∃! L : Language Bool, L = A * L + ⊤ := by
  refine ⟨⊤, ?_, ?_⟩
  · exact (sup_top_eq _).symm
  · intro L h; exact h.trans (sup_top_eq _)

-- If no prefix can be added at all, the forcing language itself is the unique solution.
example (B : Language Bool) : ∃! L : Language Bool, L = 0 * L + B := by
  rw [Language.existsUnique_ardenSolution_iff]
  exact Or.inl (Language.notMem_zero [])

-- A nullable coefficient may have distinct solutions even if a nonempty word is forced.
example : ∃ X Y : Language Bool, X ≠ Y ∧ X = 1 * X + 1 ∧ Y = 1 * Y + 1 := by
  refine ⟨1, ⊤, ?_, by simp, ?_⟩
  · intro h
    have hmem : [true] ∈ (1 : Language Bool) := h ▸ Set.mem_univ _
    simp at hmem
  · rw [one_mul]; exact (top_sup_eq _).symm

end ArdenSolutionsTest
