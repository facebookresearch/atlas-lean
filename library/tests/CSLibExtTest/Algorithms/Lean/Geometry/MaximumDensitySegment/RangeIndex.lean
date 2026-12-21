/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment.RangeIndex
meta import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment.RangeIndex

/-! Width expiry must not remove the only eligible start. Full blocks and partial blocks differ. -/

namespace Cslib.Algorithms.Lean.MaximumDensitySegment.TestsRangeIndex

private def check : IO Unit := do
  let pts := prefixes [(2,1),(0,1),(10,1)]; let r : Point := ⟨3,3,12⟩
  unless !(chain pts).any (·.index == 1) do throw (IO.userError "expected a global nonvertex")
  for d in [0,1,2,5] do
    unless ((prepare d pts).query 2 2 r).map Point.index == [1] do
      throw (IO.userError "global pruning incorrectly crossed window boundary")
#eval check

end Cslib.Algorithms.Lean.MaximumDensitySegment.TestsRangeIndex
