/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpaceGroups
import MathlibExt.Geometry.SpaceGroups.Models

/-!
# Tests for the classification of space groups

The three counts, the sizes of the two tables, the decoding of a matrix and of a row, and groups of
the catalogue with their realizations and mirror images.
-/

namespace MathlibExtTest.Geometry.SpaceGroups

open MathlibExt.Geometry.CrystallographicShared MathlibExt.Geometry.SpaceGroups
open MathlibExt.Geometry.Wallpaper (conjBy toAff)

-- The number of space groups up to affine maps that preserve the orientation.
open MathlibExt.Geometry.SpaceGroupsWanted.Geometry.SpaceGroupsProblem in
example : crystallographicCountOP 3 = 230 :=
  space_groups.1

-- The sizes of the two tables.
example : pointGroupTable.length = 73 := by decide +kernel

example : rowTable.length = 230 := by decide +kernel

-- The code of the identity matrix.
example : balancedMat 3 6643 = oneMat := by decide +kernel

-- Row 1: the four powers of a rotation of order four about the third axis, with translation parts
-- of zero, nine, six and three twelfths along this axis.
example : rowMatrices 1 = [oneMat, ((0, -1, 0), (1, 0, 0), (0, 0, 1)),
    ((-1, 0, 0), (0, -1, 0), (0, 0, 1)), ((0, 1, 0), (-1, 0, 0), (0, 0, 1))] := by decide +kernel

example : mulMat ((0, -1, 0), (1, 0, 0), (0, 0, 1)) ((0, -1, 0), (1, 0, 0), (0, 0, 1)) =
    ((-1, 0, 0), (0, -1, 0), (0, 0, 1)) := by decide +kernel

example : rowNumerators 1 = [(0, 0, 0), (0, 0, 9), (0, 0, 6), (0, 0, 3)] := by decide +kernel

-- The rows 0 and 1 have groups that no orientation-preserving affine map conjugates.
example (φ : AffineGroup 3)
    (hφ : 0 < LinearMap.det (φ.linear : E 3 →ₗ[ℝ] E 3)) : conjBy φ (rowGroup 0) ≠ rowGroup 1 :=
  fun h ↦ absurd (eq_of_conjBy_rowGroup hφ h) (by decide)

-- Row 219, the mirror image of row 0, is realized by a crystallographic group of isometries.
example : mirrorRow 0 = 219 := by decide

example : ∃ G : Subgroup (EuclideanIsom 3), IsCrystallographicGroup G ∧ ∃ φ : AffineGroup 3,
    0 < LinearMap.det (φ.linear : E 3 →ₗ[ℝ] E 3) ∧ conjBy φ (toAff G) = rowGroup 219 :=
  exists_isCrystallographicGroup 219

end MathlibExtTest.Geometry.SpaceGroups
