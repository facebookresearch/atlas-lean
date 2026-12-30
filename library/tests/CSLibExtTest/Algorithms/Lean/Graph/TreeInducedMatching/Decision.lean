/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeInducedMatching.Decision
meta import CSLibExt.Algorithms.Lean.Graph.TreeInducedMatching.Decision

/-! Cardinality on a star is one and agrees with the original sublist decision predicate. -/

namespace Cslib.Algorithms.Lean.TreeInducedMatching.DecisionTests

open MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

private def star := SimpleGraph.fromRel (fun a b : Fin 5 => a = 0 ∧ b ≠ 0)
private instance : DecidableRel star.Adj := inferInstanceAs (DecidableRel
  (SimpleGraph.fromRel (fun a b : Fin 5 => a = 0 ∧ b ≠ 0)).Adj)

example {c M} (h : solve star (fun _ => (1 : ℕ)) 0 = some (c, M)) (k : ℕ) :
    MaximumInducedMatchingFeasible (decisionInstance star k) ↔ k ≤ c := (decision_iff star 0 h k).2

private def check : IO Unit := do
  unless (solve star (fun _ => (1 : ℕ)) 0).map Prod.fst == some 1 do
    throw (IO.userError "all four star edges conflict")
  let i := decisionInstance star 2
  unless i.2.1 == [(0,1),(0,2),(0,3),(0,4)] && i.2.2 == 2 do
    throw (IO.userError "canonical original orientations and threshold")

#eval check

end Cslib.Algorithms.Lean.TreeInducedMatching.DecisionTests
