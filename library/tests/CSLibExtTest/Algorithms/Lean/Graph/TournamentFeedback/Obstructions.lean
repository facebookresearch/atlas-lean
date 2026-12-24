/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Obstructions
meta import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Obstructions

/-! The three rotations of a directed triangle represent a single constraint. -/

namespace Cslib.Algorithms.Lean.TournamentFeedback.TestsObstructions

private def hasArc (x y : Fin 4) : Bool := [(0,1),(1,2),(2,0),(3,0),(3,1),(3,2)].contains (x,y)
private def check : IO Unit := do
  let r := fun x y => hasArc x y = true
  unless clauses r Finset.univ == [[0,1,2]] do throw (IO.userError "duplicate or missing triangle")
  unless ranking r {0,2,3} == [3,2,0] do throw (IO.userError "numerical order is not arc order")
#eval check

end Cslib.Algorithms.Lean.TournamentFeedback.TestsObstructions
