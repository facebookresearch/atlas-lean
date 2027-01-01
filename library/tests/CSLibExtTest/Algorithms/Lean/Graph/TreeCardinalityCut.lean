/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeCardinalityCut
meta import CSLibExt.Algorithms.Lean.Graph.TreeCardinalityCut

/-! Bisection of this six-vertex star requires a disconnected side, not just one deleted edge. -/

namespace Cslib.Algorithms.Lean.TreeCardinalityCut.Tests

open SimpleGraph Finset

private def links : Finset (Sym2 (Fin 6)) := {s(0, 1),s(0, 2),s(0, 3),s(0, 4),s(0, 5)}
private def star := fromEdgeSet (links : Set (Sym2 (Fin 6)))
private instance : DecidableRel star.Adj := fun _ _ => decidable_of_iff' _ (fromEdgeSet_adj _)
private def w (e : Sym2 (Fin 6)) : ℤ :=
  if e = s(0, 1) then 7 else if e = s(0, 2) then 1 else if e = s(0, 3) then 6
  else if e = s(0, 4) then 2 else 3
private def leaves : Finset (Fin 6) := {2,4,5}

-- A lower bound obtained by checking every three-vertex subset, independently of the tree DP.
private theorem bound : ∀ S ∈ (univ : Finset (Fin 6)).powerset,
    S.card = 3 → 6 ≤ boundary w links S := by
  decide

example : IsLeast {c | ∃ S : Finset (Fin 6), S.card = 3 ∧ boundary w links S = c} 6 := by
  refine ⟨⟨leaves,by decide,by decide⟩,?_⟩
  rintro _ ⟨S,eq,rfl⟩; exact bound S (mem_powerset.mpr (subset_univ _)) eq

private def check : IO Unit := do
  let some row := graphProfile star w 0 | throw (IO.userError "star is a tree")
  unless row.map Prod.fst == [0,1,3,6,3,1,0] do throw (IO.userError "complete weighted profile")
  let verify (z : ℤ × Finset (Fin 6)) (k : ℕ) := z.2.card == k && boundary w links z.2 == z.1
  unless row.zipIdx.all (fun (z,k) => verify z k) do throw (IO.userError "original-edge witnesses")
  let some (c,S) := bisect star w 3 | throw (IO.userError "tree bisection")
  unless c == 6 && (S == leaves || S == leavesᶜ) do throw (IO.userError "three separated leaves")
  let signed := fun e => if e = s(0, 1) then (-5 : ℤ) else if e = s(0, 2) then 0 else w e
  unless (graphProfile star signed 1).map (List.map Prod.fst) == some [0,-5,-5,-3,-5,-5,0] do
    throw (IO.userError "negative and zero edge weights")
  unless (cutAt star w 0 7).isNone do throw (IO.userError "infeasible side size")
  let single := (⊥ : SimpleGraph (Fin 1))
  unless graphProfile single (fun _ => (1 : ℕ)) 0 == some [(0,∅),(0,{0})] do
    throw (IO.userError "single vertex, no edges")
  let cycle := SimpleGraph.fromRel (fun a b : Fin 3 => a ≠ b)
  unless (graphProfile cycle (fun _ => (1 : ℕ)) 0).isNone do throw (IO.userError "cycle")
  unless (graphProfile (⊥ : SimpleGraph (Fin 3)) (fun _ => (1 : ℕ)) 0).isNone do
    throw (IO.userError "disconnected graph")

#eval check

end Cslib.Algorithms.Lean.TreeCardinalityCut.Tests
