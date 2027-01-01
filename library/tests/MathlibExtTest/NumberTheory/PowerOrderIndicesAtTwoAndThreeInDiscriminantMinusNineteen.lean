/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerOrderIndicesAtTwoAndThreeInDiscriminantMinusNineteen

example :
    let O := QuadraticAlgebra ℤ (-5) 1
    let z := (QuadraticAlgebra.omega : O) ^ 12
    (Algebra.adjoin ℤ {z}).toSubring.toAddSubgroup.index = 3024 := by
  exact (MetaMathlibExt.power_order_indices_at_two_and_three_in_discriminant_minus_nineteen
    12 (by decide)).2.1.trans (by decide +kernel)
