/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback
meta import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback

/-! The regular five-vertex tournament has packing number one but needs two deletions. -/

namespace Cslib.Algorithms.Lean.TournamentFeedback.TestsSolve

private def arc (x y : Fin 5) := (y-x : Fin 5) ∈ ([1,2] : List (Fin 5))
private instance instDecidableRelArc : DecidableRel arc := fun x y => inferInstanceAs
  (Decidable ((y-x : Fin 5) ∈ ([1,2] : List (Fin 5))))
private def check : IO Unit := do
  let (D,ord) := solve arc Finset.univ
  unless D.card == 2 && ord.length == 3 && ord.Pairwise arc && ord.Nodup do
    throw (IO.userError "feedback optimum or surviving order")
  unless (packing (clauses arc Finset.univ)).length == 1 do throw (IO.userError "packing gap")
  let (cut,keep) := solve arc {0,2,4}
  unless cut.card == 1 && keep.length == 2 do throw (IO.userError "proper subtournament")
#eval check

end Cslib.Algorithms.Lean.TournamentFeedback.TestsSolve
