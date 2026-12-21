/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.JointsThreeHalvesAIMCombinatoricsProblem250

namespace MathlibExt.Geometry.JointsThreeHalvesAIMCombinatoricsProblem250Wanted

open MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

/-- The statement is proved and available under its name. -/
example : jointsOrderThreeHalves := jointsOrderThreeHalves_holds

/-- A family with no lines has no joints. -/
example : ({x | IsJoint (∅ : Finset (AffineSubspace ℝ E3)) x} : Set E3).ncard = 0 := by
  have : {x | IsJoint (∅ : Finset (AffineSubspace ℝ E3)) x} = ∅ := by
    ext x; simp [not_isJoint_empty]
  simp [this]

end MathlibExt.Geometry.JointsThreeHalvesAIMCombinatoricsProblem250Wanted
