/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Cut
meta import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Cut

/-! A single one-way request has a failed diagonal pair and a forward-closed cut. -/

namespace Cslib.Algorithms.Lean.StackerCrane.TestsCut
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

private def check : IO Unit := do
  let i : StackerCraneInstance := (3,[(0,1,0)],[(1,2,1)],9)
  let some (a,b,u) := obstruction (moves i) (required i) | throw (IO.userError "cut missing")
  unless a.val == 0 && b.val == 0 && u == {1,2} && (solve i).isNone do
    throw (IO.userError "invalid original-vertex cut")
#eval check

end Cslib.Algorithms.Lean.StackerCrane.TestsCut
