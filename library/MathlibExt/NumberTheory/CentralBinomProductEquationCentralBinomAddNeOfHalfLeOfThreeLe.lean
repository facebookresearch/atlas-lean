/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Central
import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfHalfLeOfTwoLe
import MathlibExt.NumberTheory.CentralBinomProductEquationOne

/-!
# Central binomial products with `a ≥ b ≥ 3`

Allen's central binomial product equation has no solution in this range for any positive shift.
-/

namespace MetaMathlibExt

/-- **Central binomial products with $a \ge b \ge 3$.** Let $x$, $a$, $b$ be natural numbers with
$x \ge 1$ and $3 \le b \le a$. Then $\binom{2(a+b)}{a+b} \ne \binom{2a}{a}\binom{x+2b}{b}$.

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Lemma 7 (`integers-2026-A26-lem-7`). -/
public theorem centralBinom_add_ne_of_half_le_of_three_le (x a b : ℕ) (hx : 0 < x)
    (hab : a + b ≤ 2 * a) (hb : 3 ≤ b) :
    (a + b).centralBinom ≠ a.centralBinom * (x + 2 * b).choose b := by
  have hb' : 0 < b := by omega
  rcases eq_or_lt_of_le (show 1 ≤ x from hx) with rfl | hx'
  · rw [ne_eq, centralBinom_add_eq_centralBinom_mul_choose_one_iff a b (by omega) hb']
    omega
  · exact centralBinom_add_ne_of_half_le_of_two_le x a b hx' hb' hab

end MetaMathlibExt
