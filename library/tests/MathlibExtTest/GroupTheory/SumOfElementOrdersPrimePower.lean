/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Finite
import MathlibExt.GroupTheory.SumOfElementOrdersPrimePower

-- A proper prime power: the page's example of order four.
example : Group.sumOfElementOrders (Multiplicative (ZMod 4)) = 11 := by
  have h := Group.sum_of_element_orders_prime_pow (Multiplicative (ZMod 4))
    Nat.prime_two (a := 2) (by decide) (by rw [Fintype.card_multiplicative, ZMod.card]; rfl)
  omega

-- The smallest allowed exponent, with an odd prime.
example : Group.sumOfElementOrders (Multiplicative (ZMod 3)) = 7 := by
  have h := Group.sum_of_element_orders_prime_pow (Multiplicative (ZMod 3))
    Nat.prime_three (a := 1) le_rfl (by rw [Fintype.card_multiplicative, ZMod.card, pow_one])
  omega
