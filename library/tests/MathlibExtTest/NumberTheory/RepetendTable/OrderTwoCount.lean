/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTable.OrderTwoCount

/-! # Tests for the count of units of order two -/

open MetaMathlibExt

-- Modulo 8 the units 3, 5, 7 have order two, and 3 = 2 ^ 2 - 1.
example : (Finset.univ.filter fun u : (ZMod 8)ˣ => orderOf u = 2).card = 2 ^ 2 - 1 := by
  calc
    _ = (Finset.univ.filter fun u : (ZMod 8)ˣ => u ^ 2 = 1 ∧ u ≠ 1).card := by
      congr 1
      exact Finset.filter_congr fun _ _ ↦ orderOf_eq_prime_iff
    _ = _ := by decide

-- Modulo 1 there is a single unit and none of order two.
example : ∃ k : ℕ, (Finset.univ.filter fun u : (ZMod 1)ˣ => orderOf u = 2).card = 2 ^ k - 1 :=
  card_orderOf_eq_two_eq_two_pow_sub_one 1
