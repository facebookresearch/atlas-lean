/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.WinningStrategies

namespace Cslib.Decidability

-- Replace the simple set in Rabin's construction with the even numbers to test the payoff.
private def evenRule (p : ℕ × ℕ × ℕ) : Bool := !decide (p.1 + p.2.1 = 2 * p.2.2)

-- At sum 6, A wins by naming 3 but loses by naming 2.
example : evenRule (2, 4, 3) = false ∧ evenRule (2, 4, 2) = true := by decide

-- For this example, B can force an odd sum regardless of A's first and third moves.
example : ∀ x z, evenRule (x, x + 1, z) = true := by
  intro x z
  simp only [evenRule, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

-- Client: on Rabin's winning game, every computable reply loses on some play.
example : ∃ W : ℕ × ℕ × ℕ → Bool, Computable W ∧
    (∃ w : ℕ → ℕ, ∀ x z, W (x, w x, z) = true) ∧
    ∀ w : ℕ → ℕ, Computable w → ∃ x z, W (x, w x, z) = false := by
  classical
  obtain ⟨W, hW, hwin, hnot⟩ := exists_three_move_winning_not_computable
  refine ⟨W, hW, hwin, fun w hw ↦ ?_⟩
  by_contra! h
  exact hnot ⟨w, hw, fun x z ↦ Bool.eq_true_of_ne_false (h x z)⟩

end Cslib.Decidability
