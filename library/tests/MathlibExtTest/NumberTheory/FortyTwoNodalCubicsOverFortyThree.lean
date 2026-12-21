/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FortyTwoNodalCubicsOverFortyThree

#print axioms MetaMathlibExt.smooth_group_orders_on_forty_two_nodal_cubics_over_the_field_of_forty_three_elements

open MetaMathlibExt MetaMathlibExt.SteinNodes

-- `r i` is `i + 1` in `ZMod 43`.
example : r 0 = 1 := by decide
example : r 41 = 42 := by decide

-- For `r = 2` the curve is `y^2 = x^3 - 12x + 16 = (x - 2)^2 (x + 4)`.
example : (W 1).a₄ = -12 ∧ (W 1).a₆ = 16 := by decide
example : (W 1).Equation 2 0 ∧ (W 1).Equation (-4) 0 := by
  simp [WeierstrassCurve.Affine.equation_iff, W, r]; decide

-- For `r = 1`, $3$ is not a square mod $43$, so the group has $44$ elements; for `r = 3`,
-- $3r = 9 = 3^2$, so it has $42$.
example : Nat.card (W 0).Point = 44 := by
  rw [smooth_group_orders_on_forty_two_nodal_cubics_over_the_field_of_forty_three_elements.2.1]
  decide
example : Nat.card (W 2).Point = 42 := by
  rw [smooth_group_orders_on_forty_two_nodal_cubics_over_the_field_of_forty_three_elements.2.1]
  decide
