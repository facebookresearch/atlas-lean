/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment.Ceiling
meta import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment.Ceiling

/-! Certification at, above and immediately below a negative optimum and on an empty window. -/

namespace Cslib.Algorithms.Lean.MaximumDensitySegment.TestsCeiling

private def check : IO Unit := do
  let xs : List (ℚ × ℚ) := [(-7,2),(-3,1)]
  unless ceiling xs 2 3 (-10/3) && ceiling xs 2 3 0 && !ceiling xs 2 3 (-10/3-1/1000) do
    throw (IO.userError "incorrect slope ceiling")
  unless ceiling xs 4 4 (-100) do throw (IO.userError "empty legal window")
#eval check

end Cslib.Algorithms.Lean.MaximumDensitySegment.TestsCeiling
