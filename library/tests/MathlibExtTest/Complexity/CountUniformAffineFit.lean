/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CountUniformAffineFit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (n : ℕ) (r t : ℝ) :
    ∃ b : ℝ, ∃! a : ℝ, ∀ i : Fin (n + 2), |(r + t * i.val) - (a + b * i.val)| ≤ 0 := by
  obtain ⟨p, q, _, unique, lower, _⟩ := count_uniform_affine_fit n (fun i => r + t * i.val)
  have e := (lower r t 0 (by simp)).1
  obtain ⟨a, ha⟩ := unique.exists
  have u := ha 0
  have z := le_antisymm e ((abs_nonneg _).trans u)
  rw [z] at unique
  exact ⟨_, unique⟩
