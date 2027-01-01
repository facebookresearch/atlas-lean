/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeTelephoneBroadcast.Rounds
meta import CSLibExt.Algorithms.Lean.Graph.TreeTelephoneBroadcast.Rounds

/-! A competing broadcast may legally idle; a newly informed vertex must wait a round. -/

namespace Cslib.Algorithms.Lean.TreeTelephoneBroadcast.RoundsTests

open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

private abbrev inst : MinimumBroadcastTimeInstance := (3,[(0,1),(1,2)],[0],5)
private def path : Rooting inst.1 where
  root := 0
  parent := fun x => if x = 2 then 1 else 0
  level := Fin.val
  lower := by decide

private instance : DecidableRel (Graph inst).Adj := inferInstanceAs
  (DecidableRel (SimpleGraph.fromRel (fun u v : Fin 3 => ((u : ℕ),(v : ℕ)) ∈ inst.2.1)).Adj)

private theorem fit : Fits path (Graph inst) := by unfold Fits; decide
private def delayed : Fin inst.1 → ℕ := fun x => if x = 0 then 0 else if x = 1 then 2 else 5
private theorem ok : path.ValidTimes delayed := by
  refine ⟨rfl,by decide,?_⟩
  have inj : ∀ x y, delayed x = delayed y → x = y := by decide
  exact fun _ _ _ _ _ h => inj _ _ h

example (j : ℕ) : BroadcastStep inst {v | delayed v ≤ j} (roundEdges path delayed (j + 1) : Set _)
    {v | delayed v ≤ j + 1} := roundEdges_step path fit ok j

-- Simultaneously calling along both edges would use vertex 1 twice, violating
-- endpoint-disjointness.
example {A B} {E : Set (Sym2 (Fin inst.1))} (h : BroadcastStep inst A E B)
    (first : s((0 : Fin inst.1), 1) ∈ E) : s((1 : Fin inst.1), 2) ∉ E := by
  intro second; exact h.2.2.1 _ first _ second (by decide) 1 (by simp) (by simp)

private def check : IO Unit := do
  unless roundEdges path delayed 1 == ∅ && roundEdges path delayed 2 == {s(0, 1)} &&
      roundEdges path delayed 4 == ∅ && roundEdges path delayed 5 == {s(1, 2)} do
    throw (IO.userError "calls in the delayed schedule")

#eval check

end Cslib.Algorithms.Lean.TreeTelephoneBroadcast.RoundsTests
