/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreePowerOrdersOfTheRootTwoField

open MetaMathlibExt NumberField Module

example {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2) (s : 𝓞 K) (S : s ^ 2 = 2) :
    (isOrder_orderOfConductor (K := K) 9 (by decide)).unitsInclMap.range.index = 12 ∧
    Nat.card (ClassGroup (orderOfConductor K 9)) = 1 := by
  have H := ordinary_and_narrow_classes_in_the_three_power_orders_of_the_root_two_field hk s S 1
  exact ⟨H.1, H.2.2.1⟩
