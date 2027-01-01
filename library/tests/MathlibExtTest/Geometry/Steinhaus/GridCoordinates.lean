/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.GridCoordinates

namespace MathlibExt.Geometry.Steinhaus

example : Nat.card ((ℤ × ℤ) ⧸ LinearMap.range (gridMul (3, 4))) = 25 := by
  have h : grid (3, 4) ≠ 0 := by
    rw [← map_zero grid, Ne, grid_injective.eq_iff]
    decide
  rw [grid_index h]
  norm_num [sqLen]

example : Complex.I / 3 ∈ rationalGrid := by
  have h := grid_mem (0, 1)
  exact rationalGrid.div_mem (by simpa [grid] using h) (by exact_mod_cast natCast_mem rationalGrid 3)

end MathlibExt.Geometry.Steinhaus
