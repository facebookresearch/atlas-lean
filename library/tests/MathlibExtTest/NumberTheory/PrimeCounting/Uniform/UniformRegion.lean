/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.UniformRegion

open DirichletCharacter

#print axioms DirichletCharacter.exists_uniform_zero_free_region

example : ∃ a : ℝ, 0 < a ∧ ∀ {y : ℝ}, 1 ≤ y →
    ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ Real.exp y →
      ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), s.im ≠ 0 → |s.im| ≤ Real.exp y →
        1 - a / y ≤ s.re → χ.regularL s ≠ 0 := by
  obtain ⟨a, ha, _, h⟩ := exists_uniform_zero_free_region
  refine ⟨a, ha, ?_⟩
  intro y hy q _ hq χ s hne ht hs hz
  exact hne (h hy hq χ s (by linarith [Real.exp_pos y]) hs hz).2.2
