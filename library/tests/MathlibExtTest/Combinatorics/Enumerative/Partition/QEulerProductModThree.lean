/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductModThree

/-! # Euler units and coefficient extraction modulo three -/

open MetaMathlibExt.QEulerProductModThree PowerSeries

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.QEulerProductModThree

local notation "R" => (ZMod 3)⟦X⟧

example : coeff 1 (euler 1) = -1 := by
  rw [euler, coeff_map, MetaMathlibExt.qEulerProduct_one, MetaMathlibExt.coeff_pentagonalSeries_one,
    map_neg, map_one]

example : eulerUnit 0 = 1 := by simp [eulerUnit]

example : ((eulerUnit 6 : Rˣ) : R) = double (euler 1 ^ 3) := by
  rw [coe_eulerUnit 6 (by decide), euler_cube 1 (by decide),
    show 6 = 2 * (3 * 1) by decide, euler_expand 2 _ (by decide) (by decide)]

example (f g : R) : slice 2 (X * triple f + X ^ 2 * triple g) = g := by
  rw [map_add, ← pow_one (X : R), slice_shift 2 1 f (by decide) (by decide)]
  simp [slice_shift 2 2 g (by decide) (by decide)]

example (f : R) : coeff 1 (slice 4 f) = coeff 7 f := coeff_slice 4 1 f

end MathlibExtTest.Combinatorics.Enumerative.Partition.QEulerProductModThree
