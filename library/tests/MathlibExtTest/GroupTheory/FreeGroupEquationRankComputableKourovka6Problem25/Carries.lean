/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Carries

namespace MathlibExt.GroupTheory.WordCompression

-- Two different decompositions of the same length, including two uses of one parameter.
example (x : Fin 4 → ℕ) (h : x 1 + x 1 = x 2 + x 3) (h₀ : x 0 = 1) :
    ∃ y : Fin 4 → ℕ, (∀ i, y i < runBound 2) ∧ y 0 = 1 ∧
      (∀ i, y i % 2 = x i % 2) ∧ y 1 + y 1 = y 2 + y 3 := by
  obtain ⟨y, f, hy, hp, hfix, _, _, he⟩ :=
    shortenSums x [[1, 1], [2, 3]] (n := 2) (by decide) (by simp)
  refine ⟨y, hy, (hfix 0 h₀.le).trans h₀, hp, ?_⟩
  have h₁ := he [1, 1] (by simp)
  have h₂ := he [2, 3] (by simp)
  simp [h] at h₁ h₂
  exact h₁.symm.trans h₂

example : runBound 0 = 4 := by decide

end MathlibExt.GroupTheory.WordCompression
