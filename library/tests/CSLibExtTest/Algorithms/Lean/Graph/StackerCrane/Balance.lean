/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Balance
meta import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Balance

/-! The optimal bill really includes a second paid use of the outbound arc. -/

namespace Cslib.Algorithms.Lean.StackerCrane.TestsBalance
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

private def check : IO Unit := do
  let some (v,c) := solve repeatInstance | throw (IO.userError "lost covering route")
  unless v == 5 && c.length == 5 && (c.map Fin.val).count 0 == 2 && accepts repeatInstance do
    throw (IO.userError "at-least-once separation")
#eval check

end Cslib.Algorithms.Lean.StackerCrane.TestsBalance
