/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching.Intervals
meta import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching.Intervals

/-! Shorter rows use absolute vertex costs and do not reuse the wrong starting offset. -/

namespace Cslib.Algorithms.Lean.BottleneckMatching.TestsIntervals

private def check : IO Unit := do
  let cost := fun a b : ℕ => 10*a+b
  let T := table (fun _ _ => true) cost 5 4
  let some z := lookup T 1 2 | throw (IO.userError "missing offset cell")
  unless T.size == 5 && (T.getD 4 #[]).size == 2 && z.score == 12 && z.mate 0 == 1 do
    throw (IO.userError "wrong interval or orientation")
  unless (lookup T 0 3).isNone && (lookup T 4 2).isNone do throw (IO.userError "invalid cell")
#eval check

end Cslib.Algorithms.Lean.BottleneckMatching.TestsIntervals
