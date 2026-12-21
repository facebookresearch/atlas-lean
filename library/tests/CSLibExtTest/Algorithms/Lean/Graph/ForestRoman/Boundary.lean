/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Boundary
meta import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Boundary

/-! Only a true edge to a two settles a needy zero. -/

namespace Cslib.Algorithms.Lean.ForestRoman.TestsBoundary

example : merge true .need .two = .settled ∧ merge false .need .two = .need := by decide
private def check : IO Unit := do
  let ps : List Cell := [(.need,0),(.two,4)]; let cs : List Cell := [(.need,0),(.two,1)]
  let t := (joinRows true ps cs).map (fused true)
  unless t.contains (.settled,1) && t.contains (.two,4) && !t.contains (.need,0) do
    throw (IO.userError "incorrect supported, supporting, or unsupported zero")
#eval check

end Cslib.Algorithms.Lean.ForestRoman.TestsBoundary
