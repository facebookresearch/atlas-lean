/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeStrongEdgeColoring
meta import CSLibExt.Algorithms.Lean.Graph.TreeStrongEdgeColoring

/-! Sharp local degree sum on a subdivided four-spoke star and on a double star. -/

namespace Cslib.Algorithms.Lean.TreeStrongEdgeColoring.Tests

open Finset SimpleGraph

private abbrev subdiv := fromRel fun u v : Fin 9 =>
  (u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (1 ≤ u.val ∧ u.val ≤ 4 ∧ v.val = u.val + 4)
private abbrev double := fromRel fun u v : Fin 7 =>
  (u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (u = 1 ∧ 5 ≤ v.val)

-- Its six original edges comprise the two stars about the central edge.
example {k c} (strong : Strong double c) (used : Uses double k c) : 6 ≤ k := by
  have h := starBound_le double strong used
  have deg0 : double.degree 0 = 4 := by decide
  have deg1 : double.degree 1 = 3 := by decide
  have localBound := pair_le double (u := 0) (v := 1) (by decide)
  rw [deg0,deg1] at localBound; exact localBound.trans h

private def check : IO Unit := do
  unless (List.finRange 9).all (fun r => (solve subdiv r).map Prod.fst == some 5) do
    throw (IO.userError "subdivided 4-star needs five colors, not four or seven")
  let some (k,c) := solve double 5 | throw (IO.userError "double star rejected")
  unless k == 6 && (double.edgeFinset.image c).card == 6 do
    throw (IO.userError "all edges of this double star must have distinct colors")
  unless (solve (⊥ : SimpleGraph (Fin 1)) 0).map Prod.fst == some 0 do
    throw (IO.userError "singleton uses zero colors")
  unless (solve (⊤ : SimpleGraph (Fin 3)) 0).isNone && (solve (⊥ : SimpleGraph (Fin 2)) 1).isNone do
    throw (IO.userError "only trees accepted")

#eval check

end Cslib.Algorithms.Lean.TreeStrongEdgeColoring.Tests
