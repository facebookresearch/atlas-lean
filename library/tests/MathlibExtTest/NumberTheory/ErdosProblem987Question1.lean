/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem987Question1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for Erdős Problem 987, question 1

Apply the conjecture to a decreasing sequence in `(0, 1)` and derive frequency tail
unboundedness for every admissible sequence.
-/

namespace MathlibExtTest.NumberTheory.ErdosProblem987Question1

open MathlibExt.NumberTheory.ErdosProblem987Question1Wanted

example : Filter.limsup (Aseq (fun j : ℕ => 1 / ((j : ℝ) + 2))) Filter.atTop =
    (⊤ : EReal) := by
  apply conjecture_holds
  intro j
  have hpos : 0 < (j : ℝ) + 2 := by positivity
  refine ⟨by positivity, (div_lt_iff₀ hpos).2 ?_⟩
  linarith [Nat.cast_nonneg (α := ℝ) j]

example (x : ℕ → ℝ) (hx : ∀ j, 0 < x j ∧ x j < 1) (B : ℝ) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ (B : EReal) < Aseq x k := by
  have h : (B : EReal) < Filter.limsup (Aseq x) Filter.atTop := by
    rw [conjecture_holds x hx]
    exact EReal.coe_lt_top B
  exact Filter.frequently_atTop.mp (Filter.frequently_lt_of_lt_limsup (h := h)) K

end MathlibExtTest.NumberTheory.ErdosProblem987Question1
