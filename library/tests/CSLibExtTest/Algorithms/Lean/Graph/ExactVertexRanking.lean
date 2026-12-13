/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ExactVertexRanking
meta import CSLibExt.Algorithms.Lean.Graph.ExactVertexRanking

/-! Root choice on paths, palette reuse across components, and a verified clique lower bound. -/

namespace Cslib.Algorithms.Lean.ExactVertexRanking.Tests

open Finset SimpleGraph MetaMathlibExt.Complexity.NPComplete.VertexRanking

private abbrev path (n : ℕ) := fromRel (fun a b : Fin n => b.val = a.val + 1)

-- Every pair of different vertices is joined by a one-edge simple path. Thus all four
-- vertices of the clique require different ranks, independently of the subset computation.
private theorem four_le {k : ℕ} {c : Fin 4 → Fin k} (h : IsVertexRanking ⊤ c) : 4 ≤ k := by
  have inj : Function.Injective c := by
    intro x y eq; by_contra ne
    have adj : (⊤ : SimpleGraph (Fin 4)).Adj x y := ne
    obtain ⟨z,m,lt⟩ := h adj.toWalk adj.isPath_toWalk ne eq
    rw [adj.support_toWalk] at m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> simp_all
  simpa using Fintype.card_le_of_injective c inj

example : (solve (⊤ : SimpleGraph (Fin 4))).1 = 4 := by
  apply le_antisymm
  · apply (threshold _ _).mp; refine ⟨id,?_⟩; intro x y p hp ne eq; exact (ne eq).elim
  · obtain ⟨_,_,h⟩ := solve_spec (⊤ : SimpleGraph (Fin 4)); exact four_le h

private def check : IO Unit := do
  let (h,c) := solve (path 7)
  unless h == 3 && c.toList == [0,1,0,2,0,1,0] do
    throw (IO.userError "the middle of the seven-vertex path must receive the unique top rank")
  unless (solve (path 8)).1 == 4 do throw (IO.userError "eight path vertices require a fourth rank")
  let vertices : Finset (Fin 7) := {0,1,2,4,5,6}
  unless (ranking (path 7) vertices).1 == 2 do throw (IO.userError "disjoint paths reuse ranks")
  unless (solve (⊥ : SimpleGraph (Fin 0))).1 == 0 && (solve (⊥ : SimpleGraph (Fin 5))).1 == 1 do
    throw (IO.userError "empty versus nonempty edgeless graphs")

#eval check

end Cslib.Algorithms.Lean.ExactVertexRanking.Tests
