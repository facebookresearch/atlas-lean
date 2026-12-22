/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Decision
meta import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Decision

/-! Decoded affordability, malformedness and labeled replay are separate tests. -/

namespace Cslib.Algorithms.Lean.StackerCrane.TestsDecision
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

private def check : IO Unit := do
  let i : StackerCraneInstance := (2,[(0,1,5)],[(0,1,1)],6)
  let M := moves i
  let trueRoute : List (Fin 3) := [0,2]; let wrong : List (Fin 3) := [1,2]
  unless replay M (required i) trueRoute == some 6 && (replay M (required i) wrong).isNone &&
      decideBits (MetaMathlibExt.BitstringEncoding.bitEncode i) &&
      !accepts (2,[(0,1,5)],[(0,1,1)],5) && !accepts (0,[],[],0) do
    throw (IO.userError "budget, validity or parallel-ID replay")
#eval check

end Cslib.Algorithms.Lean.StackerCrane.TestsDecision
