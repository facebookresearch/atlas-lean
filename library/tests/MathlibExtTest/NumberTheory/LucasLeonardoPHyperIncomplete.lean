/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperLeonardoPRec
import MathlibExt.NumberTheory.LucasLeonardoPHyperIncomplete
import Mathlib.Tactic.NormNum

/-!
# Tests for the hyper Lucas–Leonardo `p`-number identity
-/

open MetaMathlibExt MathlibExt.NumberTheory.LeonardoPWanted

-- The entry 19 in the paper's order-one table for `p = 2`, computed from the
-- hyper Leonardo recurrence and the comparison of the two hyper sequences.
example : hyperLucasLeonardoP 2 3 1 = 19 := by
  have hrec := (hyperLeonardoP_rec 2 (by decide)).1
  have h₁ := hrec 1 1 (by decide) (by decide)
  have h₂ := hrec 2 1 (by decide) (by decide)
  have h₃ := hrec 3 1 (by decide) (by decide)
  rw [hyperLucasLeonardoP_eq_hyperLeonardoP 2 3 1 (by decide) (by decide) (by decide)]
  norm_num [h₃, h₂, h₁, hyperLeonardoP_zero_left, (hyperLeonardoP_rec 2 (by decide)).2,
    leonardoPK_recurrence 2 2 0, leonardoPK_of_le 2 2 0 (by decide),
    leonardoPK_of_le 2 2 1 (by decide), leonardoPK_of_le 2 2 2 (by decide), Nat.choose_zero_right]

-- The other side at the same indices, computed from ordinary Lucas–Leonardo values.
example : (lucasLeonardoP 2 6 : ℚ) - incompleteLucasLeonardoP 2 6 0 -
    2 * ((4 : ℕ).choose 1 : ℚ) = 19 := by
  have h₁ := lucasLeonardoP_of_le 2 (by decide : 1 ≤ 1) (by decide)
  have h₂ := lucasLeonardoP_of_le 2 (by decide : 1 ≤ 2) (by decide)
  have h₃ := lucasLeonardoP_of_lt 2 (by decide : 2 < 3)
  have h₄ := lucasLeonardoP_of_lt 2 (by decide : 2 < 4)
  have h₅ := lucasLeonardoP_of_lt 2 (by decide : 2 < 5)
  have h₆ := lucasLeonardoP_of_lt 2 (by decide : 2 < 6)
  rw [incompleteLucasLeonardoP_zero 2 6 (by decide)]
  norm_num [h₆, h₅, h₄, h₃, h₂, h₁, lucasLeonardoP_zero, Nat.choose_one_right]

-- At order two the incomplete side already includes a positive-order term.
example : hyperLucasLeonardoP 2 3 2 =
    (lucasLeonardoP 2 9 : ℚ) - incompleteLucasLeonardoP 2 9 1 - 20 := by
  rw [hyperLucasLeonardoP_eq 2 3 2 (by decide) (by decide) (by decide)]
  have hc : (5 : ℕ).choose 2 = 10 := by decide
  norm_num [hc]
