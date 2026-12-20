/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Budget
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Budget

/-! Padding meets the literal requested count, even on an empty instance. -/

namespace Cslib.Algorithms.Lean.OfflinePacking.TestsBudget

private def check : IO Unit := do
  unless withBudget [] 0 2 == some [[],[]] && (withBudget [1,1,1] 2 1).isNone do
    throw (IO.userError "budget threshold")
  let some bs := withBudget [0,0] 0 3 | throw (IO.userError "zero-size inputs fit")
  unless bs.length == 3 && bs.flatten.length == 2 && bs.drop 1 == [[],[]] do
    throw (IO.userError "padding altered the items")
#eval check

end Cslib.Algorithms.Lean.OfflinePacking.TestsBudget
