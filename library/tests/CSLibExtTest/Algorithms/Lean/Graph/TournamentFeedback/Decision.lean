/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Decision
meta import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Decision
import Mathlib.Tactic.IntervalCases

/-! Original-arc threshold, unique deletion on overlapping cycles, and malformed input. -/

namespace Cslib.Algorithms.Lean.TournamentFeedback.TestsDecision

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
private abbrev E := [(0,1),(0,2),(0,4),(1,3),(2,1),(3,0),(3,2),(4,1),(4,2),(4,3)]
private theorem realThreshold (k) : FeedbackVertexSetDirectedFeasible (5,E,k) ↔
    (Decision.optimize (5,E,k)).1.card ≤ k := by
  apply Decision.feasible_iff
  · change E.Nodup ∧ ∀ a ∈ E, a.1 < 5 ∧ a.2 < 5 ∧ a.1 ≠ a.2
    decide
  · intro u hu v hv neq
    change (u,v) ∈ E ↔ (v,u) ∉ E
    interval_cases u <;> interval_cases v <;> first | contradiction | decide

private def check : IO Unit := do
  let some (d,ord) := Decision.checked (5,E,0) | throw (IO.userError "valid tournament rejected")
  unless d == {3} && ord.map Fin.val == [0,4,2,1] do throw (IO.userError "wrong original labels")
  unless (Decision.withinBudget (5,E,0)).isNone && (Decision.withinBudget (5,E,1)).isSome do
    throw (IO.userError "incorrect directed feedback threshold")
  unless (Decision.checked (2,[],1)).isNone && (Decision.checked (2,[(0,1),(1,0)],1)).isNone &&
      (Decision.checked (2,[(0,1),(0,1)],1)).isNone && (Decision.checked (2,[(0,2)],1)).isNone &&
      (Decision.checked (1,[(0,0)],1)).isNone do throw (IO.userError "malformed arcs")
  unless (Decision.checked (0,[],0)).isSome && (Decision.checked (1,[],0)).isSome do
    throw (IO.userError "valid trivial tournament")
#eval check

end Cslib.Algorithms.Lean.TournamentFeedback.TestsDecision
