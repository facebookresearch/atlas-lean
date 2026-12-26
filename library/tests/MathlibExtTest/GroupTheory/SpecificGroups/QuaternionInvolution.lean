/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecificGroups.QuaternionInvolution
import Mathlib.Tactic.NormNum

open QuaternionGroup

-- The k = 0 endpoint uses the square of the order-four generator.
example (g : QuaternionGroup 1) : orderOf g = 2 ↔ g = (xa 0 : QuaternionGroup 1) ^ 2 := by
  simpa only [pow_zero, pow_one, xa_sq, Nat.cast_one] using
    orderOf_eq_two_iff_eq_half_turn (k := 0) g

-- In Q₁₆ the half-turn is the fourth power, not the square, of a 1.
example : orderOf (a 4 : QuaternionGroup 4) = 2 := by
  apply (orderOf_eq_two_iff_eq_half_turn (k := 2) (a 4)).2
  rw [a_one_pow]
  norm_num

-- An element in the other coset is not the involution in Q₈.
example : orderOf (xa 1 : QuaternionGroup 2) ≠ 2 := by
  intro h
  have he := (orderOf_eq_two_iff_eq_half_turn (k := 1) (xa 1)).1 h
  simp only [a_one_pow, reduceCtorEq] at he
