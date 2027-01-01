/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OverordersOfTheDyadicTensorOrderForTwoAndMinusSix

example :
    let D := QuadraticAlgebra ℤ_[2] 2 0
    let O := QuadraticAlgebra D (-1) (-1)
    ∃ B : Subalgebra D O, B.toSubring.toAddSubgroup.index = 8 ∧
      B.toSubsemiring.toSubmonoid.units.index = 12 := by
  intro D O
  obtain ⟨B, _, _, _, H⟩ :=
    MetaMathlibExt.overorders_of_the_dyadic_tensor_order_for_two_and_minus_six
  exact ⟨B 3, (H 3).2.2.1, (H 3).2.2.2.1.trans (by decide)⟩
