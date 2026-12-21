/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Traceback
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Traceback

/-! Two independent adjacent-pair requirements leave a path and its reverse. -/

namespace Cslib.Algorithms.Lean.ConsecutiveOnes.TestsTraceback

private def check : IO Unit := do
  let rs : List (Finset (Fin 3)) := [{0,1},{1,2}]; let B := build rs 3
  let all := enumerate rs B 3 Finset.univ
  unless all.length == 2 && all.contains [0,1,2] && all.contains [2,1,0] &&
      (trace rs B 3 Finset.univ).isSome do throw (IO.userError "incomplete traced family")
#eval check

end Cslib.Algorithms.Lean.ConsecutiveOnes.TestsTraceback
