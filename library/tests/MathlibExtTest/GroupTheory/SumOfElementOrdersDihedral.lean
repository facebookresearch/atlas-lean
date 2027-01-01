/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.GroupTheory.SumOfElementOrdersDihedral

open Group

example : sumOfElementOrders (DihedralGroup 1) = 3 := by
  norm_num [sum_of_element_orders_dihedral.1 1,
    sum_of_element_orders_eq_one_of_subsingleton (Multiplicative (ZMod 1))]

example : sumOfElementOrders (DihedralGroup 2) = 7 := by
  norm_num [sum_of_element_orders_dihedral.1 2,
    sum_of_element_orders_eq_three_of_card_eq_two (Multiplicative (ZMod 2))
      (by rw [Fintype.card_multiplicative, ZMod.card])]

example : squareNormalizedSumOfElementOrders (DihedralGroup 3) = 13 / 36 :=
  (sum_of_element_orders_dihedral.2.1 3 Nat.prime_three ⟨1, rfl⟩).2.2.2.mpr rfl

example : squareNormalizedSumOfElementOrders (DihedralGroup 5) < 13 / 36 := by
  have h := sum_of_element_orders_dihedral.2.1 5 (by decide) ⟨2, rfl⟩
  exact lt_of_le_of_ne h.2.2.1 (mt h.2.2.2.mp (by decide))

example : sumOfElementOrders (Equiv.Perm (Fin 3)) = 13 :=
  sum_of_element_orders_dihedral.2.2.2
