/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Logic.PolynomialInterpretationLinear
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for the positivity criterion of linear expressions on the positive integers -/

namespace MathlibExtTest.Logic.PolynomialInterpretationLinear

open MathlibExt.Logic.PolynomialInterpretation

/-- $2 a_1 + a_2 - 2 > 0$ for all natural numbers $a_1, a_2 \ge 1$. -/
example (a : Fin 2 → ℕ) (ha : ∀ i, 1 ≤ a i) : 0 < 2 * (a 0 : ℤ) + a 1 - 2 := by
  have h := (forall_sum_mul_add_pos_iff ![2, 1] (-2)).2 ⟨by decide, by decide⟩ a ha
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using h

/-- $a_1 - a_2 + 5 > 0$ fails for some natural numbers $a_1, a_2 \ge 1$. -/
example : ¬ ∀ a : Fin 2 → ℕ, (∀ i, 1 ≤ a i) → 0 < ∑ i, ![1, -1] i * (a i : ℤ) + 5 := by
  rw [forall_sum_mul_add_pos_iff]
  exact fun h => absurd (h.1 1) (by decide)

/-- With one index, $k_1 = 1$ and $k = -1$, so that $\sum_i k_i + k = 0$: $a_1 - 1 > 0$ fails for
some natural number $a_1 \ge 1$. -/
example : ¬ ∀ a : Fin 1 → ℕ, (∀ i, 1 ≤ a i) → 0 < ∑ i, ![1] i * (a i : ℤ) + (-1) := by
  rw [forall_sum_mul_add_pos_iff]
  exact fun h => absurd h.2 (by decide)

/-- For every integer $k$ and the empty index set: $\sum_i k_i a_i + k > 0$ for every family of
natural numbers $a_i \ge 1$ if and only if $k > 0$. -/
example (k : ℤ) :
    (∀ a : Fin 0 → ℕ, (∀ i, 1 ≤ a i) → 0 < ∑ i, (![] : Fin 0 → ℤ) i * a i + k) ↔ 0 < k := by
  rw [forall_sum_mul_add_pos_iff]
  simp

end MathlibExtTest.Logic.PolynomialInterpretationLinear
