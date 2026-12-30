/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.UniformCosts

/-! # Empty cost and the remaining primes at the last cutoff -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example {m : ℕ} (β : Fin m → ℝ) : ∃ E : ℝ, ∀ α : Fin m → ℝ,
    1 ≤ E * shiftFactor β α 1 := by
  obtain ⟨E, _, h⟩ := exists_cost_bound β
  exact ⟨E, fun α => by simpa using h α 1 le_rfl ∅⟩

example (β : Fin 1 → ℝ) (h : ∀ k, 0 ≤ β k) :
    ∃ B : ℝ, ∀ (α : Fin 1 → ℝ) (t : ℝ),
      2 * ‖block (cutCoeff β α 2) (Nat.primesLE ⌊Real.exp 2⌋₊) t‖ ≤ B := by
  obtain ⟨B, _, hb⟩ := exists_small_block_bound h
  exact ⟨B, fun α t => hb α _ _ t (by norm_num) (by norm_num)⟩

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
