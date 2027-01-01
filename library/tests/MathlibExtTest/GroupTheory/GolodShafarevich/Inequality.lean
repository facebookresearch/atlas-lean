/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GolodShafarevich.Inequality

/-!
# Tests for the augmentation filtration and strict numerical bound
-/

open GolodShafarevich.Internal

example (I : Submodule ℚ ℚ) : gsFilt I 0 = ⊤ := rfl

example (n : ℕ) : gsFilt (⊥ : Submodule ℚ ℚ) (n + 1) = ⊥ := by
  simp [gsFilt]

example (b : ℕ → ℕ) (h₀ : b 0 = 0) (h₁ : b 1 = 1)
    (h : ∀ m, 1 + 2 * b (m + 1) ≤ b (m + 2) + b m) (D : ℕ) : ∃ m, D < b m := by
  by_contra! hb
  have := sq_lt_four_mul_of_recurrence b (d := 2) (r := 1) (by decide) h₀ h₁ hb
    (by simpa using h)
  norm_num at this
