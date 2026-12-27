/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SumOfElementOrdersRatio

open MathlibExt.GroupTheory.SumOfElementOrdersRatioWanted

private abbrev C₁ := Multiplicative (ZMod 1)
private abbrev C₂ := Multiplicative (ZMod 2)

example : (sumOfElementOrdersRatio C₁).val = 1 := by
  refine (sumOfElementOrdersRatio C₁).property.1.trans ?_
  change (Group.sumOfElementOrders C₁ : ℚ) / (Group.sumOfElementOrders C₁ : ℚ) = 1
  simp only [Group.sum_of_element_orders_eq_one_of_subsingleton, Nat.cast_one, div_one]

example : (sumOfElementOrdersRatio C₂).val = 1 := by
  refine (sumOfElementOrdersRatio C₂).property.1.trans ?_
  change (Group.sumOfElementOrders C₂ : ℚ) / (Group.sumOfElementOrders C₂ : ℚ) = 1
  exact div_self (Nat.cast_ne_zero.mpr (Group.sum_of_element_orders_pos C₂).ne')
