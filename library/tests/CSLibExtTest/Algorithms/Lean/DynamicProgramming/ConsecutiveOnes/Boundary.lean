/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Boundary
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Boundary

/-! A row with a past and a future mark forces the next choice; a completed row does not. -/

namespace Cslib.Algorithms.Lean.ConsecutiveOnes.TestsBoundary

private def check : IO Unit := do
  let rs : List (Finset (Fin 4)) := [{0,2}]
  unless decide (Allows rs {1,2,3} 2) && !decide (Allows rs {1,2,3} 1) &&
      decide (Allows rs {1,3} 1) do throw (IO.userError "straddling row")
#eval check

end Cslib.Algorithms.Lean.ConsecutiveOnes.TestsBoundary
