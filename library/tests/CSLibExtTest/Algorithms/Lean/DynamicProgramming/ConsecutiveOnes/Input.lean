/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Input
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Input

/-! Ragged input, impossible input and the unique empty order have distinct results. -/

namespace Cslib.Algorithms.Lean.ConsecutiveOnes.TestsInput

private def check : IO Unit := do
  let .error 1 := solveRows 2 [[true,false],[true],[]] | throw (IO.userError "ragged row")
  let .ok (0,none) := solveRows 3 [[true,true,false],[true,false,true],[false,true,true]]
    | throw (IO.userError "three incompatible adjacencies")
  let .ok (1,some []) := solveRows 0 [[],[]] | throw (IO.userError "empty ordering")
#eval check

end Cslib.Algorithms.Lean.ConsecutiveOnes.TestsInput
