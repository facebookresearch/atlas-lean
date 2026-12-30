/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.RandomThreeSatFirstMoment

/-!
# Tests for the first-moment bound of random 3-SAT

The examples check that a formula on $100$ variables with $600$ clauses, drawn independently and
uniformly among the clauses on $3$ distinct variables, is satisfiable with probability less than
$3 \cdot 10^{-5}$; that on $3$ variables, where there are $8$ clauses, the assignment with every
variable true satisfies exactly $7$ clauses and exactly $49$ of the $64$ formulas with $2$ clauses;
and that $6$ is an upper threshold cutoff. No example assumes a hypothesis.
-/

namespace CSLibExt.Combinatorics.RandomThreeSatFirstMoment

open CSLibExt.Combinatorics.RandomThreeSat

/-- A formula on $100$ variables with $600$ clauses is satisfiable with probability less than
$3 \cdot 10^{-5}$. -/
example : satProb 100 600 < 3 / 100000 := by
  refine (satProb_le 100 600).trans_lt ?_
  rw [show (2 : ℝ) ^ 100 * (7 / 8) ^ 600 = (2 * (7 / 8) ^ 6) ^ 100 by rw [mul_pow, ← pow_mul]]
  norm_num

/-- On $3$ variables, the assignment with every variable true satisfies exactly $7$ of the $8$
clauses. -/
example : Nat.card {c : Clause 3 // clauseSat (fun _ => true) c} = 7 := by
  rw [card_clauseSat]
  rfl

/-- On $3$ variables, the assignment with every variable true satisfies exactly $49$ of the $64$
formulas with $2$ clauses. -/
example : Nat.card {F : Formula 3 2 // ∀ j, clauseSat (fun _ => true) (F j)} = 49 := by
  have h := card_formula_sat (n := 3) (m := 2) (fun _ => true)
  rw [Nat.card_eq_fintype_card (α := Formula 3 2), Fintype.card_fun, card_clause,
    Fintype.card_fin] at h
  have h49 : (7 / 8 : ℝ) ^ 2 * (((8 * Nat.choose 3 3) ^ 2 : ℕ) : ℝ) = 49 := by norm_num
  exact_mod_cast h.trans h49

/-- The real $6$ is an upper threshold cutoff. -/
example : IsUpperCutoff 6 :=
  (lt_26_div_5).2.mono (by norm_num)

end CSLibExt.Combinatorics.RandomThreeSatFirstMoment
