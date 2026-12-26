/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantPseudoperfect.AbundantBound
import Mathlib.Tactic

/-!
# The sufficient constant and the obstruction at seventy
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.ErdosProblem825Wanted

example : ∃ C : ℝ, 2 < C ∧ ∀ n : ℕ, (σ 1 n : ℝ) > C * n → Nat.Pseudoperfect n := by
  obtain ⟨C, hC, h⟩ := conjecture_holds.1
  exact ⟨C, conjecture_holds.2 C hC h, h⟩

example {C : ℝ} (h : ∀ n : ℕ, (σ 1 n : ℝ) > C * n → Nat.Pseudoperfect n) :
    (144 : ℝ) / 70 ≤ C := by
  rw [div_le_iff₀ (by norm_num)]
  by_contra! hC
  apply Nat.weird_seventy.2
  apply h
  rw [show σ 1 70 = 144 by rw [ArithmeticFunction.sigma_one_apply]; decide]
  exact_mod_cast hC

example (C : ℝ) : ¬ ((σ 1 0 : ℝ) > C * 0) := by simp

end MathlibExt.NumberTheory.ErdosProblem825Wanted
