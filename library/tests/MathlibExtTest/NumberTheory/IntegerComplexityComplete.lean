/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegerComplexityComplete

set_option autoImplicit false

namespace MathlibExtTest.NumberTheory.IntegerComplexityComplete

open MathlibExt.NumberTheory.IntegerComplexityWanted

-- Positive checks at concrete values.

example : IsGreatest {v | ∃ e : IntegerComplexity.Expr, e.count = 6 ∧ e.eval = v} 9 := by
  simpa using isGreatest_eval_of_count 6 (by omega)

example : IsGreatest {v | ∃ e : IntegerComplexity.Expr, e.count = 7 ∧ e.eval = v} 12 := by
  simpa using isGreatest_eval_of_count 7 (by omega)

example : IsGreatest {v | ∃ e : IntegerComplexity.Expr, e.count = 8 ∧ e.eval = v} 18 := by
  simpa using isGreatest_eval_of_count 8 (by omega)

example (L : ℕ → ℕ) (hL1 : L 1 = 1) (hLp : ∀ p : ℕ, p.Prime → L p = 1 + L (p - 1))
    (hLprod : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → 2 ≤ l.length →
      L l.prod = (l.map L).sum) :
    3 * Real.log (10 : ℕ) / Real.log 3 ≤ (cx 10 : ℝ) ∧ cx 10 ≤ L 10 ∧
      (L 10 : ℝ) ≤ 3 * Real.log (10 : ℕ) / Real.log 2 :=
  three_logb_three_le_complexity_le_lengthL L hL1 hLp hLprod 10 (by omega)

-- Negative check: `n ≥ 2` is necessary in `isGreatest_eval_of_count` (`n = 1` gives `4` on the
-- formula `if 1 % 3 = 1 then 4 * 3^(0 - 1) = 4`, while the only count-1 expression has value `1`).
example : ¬ IsGreatest {v | ∃ e : IntegerComplexity.Expr, e.count = 1 ∧ e.eval = v}
    (if 1 % 3 = 0 then 3 ^ (1 / 3)
      else if 1 % 3 = 1 then 4 * 3 ^ (1 / 3 - 1) else 2 * 3 ^ (1 / 3)) := by
  rintro ⟨⟨e, hc, he⟩, -⟩
  cases e with
  | one => simp at he
  | add e₁ e₂ =>
    have := IntegerComplexity.Expr.count_pos e₁
    have := IntegerComplexity.Expr.count_pos e₂
    simp [IntegerComplexity.Expr.count_add] at hc
    omega
  | mul e₁ e₂ =>
    have := IntegerComplexity.Expr.count_pos e₁
    have := IntegerComplexity.Expr.count_pos e₂
    simp [IntegerComplexity.Expr.count_mul] at hc
    omega

end MathlibExtTest.NumberTheory.IntegerComplexityComplete
