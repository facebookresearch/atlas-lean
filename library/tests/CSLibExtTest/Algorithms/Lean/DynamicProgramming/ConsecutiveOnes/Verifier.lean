/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Verifier
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Verifier

/-! A gap identifies its original row; duplicate columns in an alleged order are invalid. -/

namespace Cslib.Algorithms.Lean.ConsecutiveOnes.TestsVerifier

private def check : IO Unit := do
  let A : Fin 1 → Fin 3 → Bool := fun _ i => i != 1
  unless (gap? A [0,1,2]).isSome && !verify A [0,1,2] && verify A [0,2,1] &&
      !verify A [0,0,1] do throw (IO.userError "invalid gap or witness")
  -- Both prefixes leave column 2 unused. Their histories are not interchangeable:
  -- the first one already skipped an unfinished marked row at its second step.
  unless !verify A [0,1,2] && verify A [1,0,2] do throw (IO.userError "illegal prefix")
  unless decide (Allows ([] : List (Finset (Fin 3))) {2} 0) do
    throw (IO.userError "the row test is not the unused-column test")
#eval check

end Cslib.Algorithms.Lean.ConsecutiveOnes.TestsVerifier
