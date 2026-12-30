/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SumOfElementOrdersProduct
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Tests for multiplicativity of the order sum

Check the trivial factor, distinct prime orders and two factors of the same prime order.
-/

open Group

private abbrev C (n : ℕ) := Multiplicative (ZMod n)

example (G : Type*) [Group G] [Fintype G] :
    sumOfElementOrders (G × C 1) = sumOfElementOrders G * sumOfElementOrders (C 1) := by
  rw [sumOfElementOrders_prod_eq_iff]
  simp [C]

example : sumOfElementOrders (C 2 × C 3) = 3 * sumOfElementOrders (C 3) := by
  rw [(sumOfElementOrders_prod_eq_iff _ _).mpr (by decide),
    sum_of_element_orders_eq_three_of_card_eq_two _ (by decide)]

example : sumOfElementOrders (C 2 × C 2) ≠ sumOfElementOrders (C 2) ^ 2 := by
  rw [sq, Ne, sumOfElementOrders_prod_eq_iff]
  decide
