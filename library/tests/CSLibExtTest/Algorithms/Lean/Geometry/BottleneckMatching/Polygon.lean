/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching.Polygon
meta import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching.Polygon
import Mathlib.Algebra.Order.Field.Rat
meta import Mathlib.Algebra.Order.Field.Rat

/-! Test the actual segment-intersection predicate on convex square diagonals and opposite sides. -/

namespace Cslib.Algorithms.Lean.BottleneckMatching.TestsPolygon

open Cslib.Algorithms.Lean.Geometry
private def check : IO Unit := do
  let a : ℚ × ℚ := (0,0); let b : ℚ × ℚ := (1,0)
  let c : ℚ × ℚ := (1,1); let d : ℚ × ℚ := (0,1)
  unless (segmentsIntersect a c b d).ret && !(segmentsIntersect a b c d).ret do
    throw (IO.userError "interior crossings versus separated edges")
#eval check

-- In the scrambled order (0,0),(1,1),(1,0),(0,1), the two nonalternating index
-- pairs trace the square's intersecting diagonals.
example : (segmentsIntersect ((0,0) : ℚ × ℚ) (1,1) (1,0) (0,1)).ret = true ∧
    ¬ NoncrossingPartition.Alternates 0 1 2 3 := by
  unfold NoncrossingPartition.Alternates
  decide +kernel

end Cslib.Algorithms.Lean.BottleneckMatching.TestsPolygon
