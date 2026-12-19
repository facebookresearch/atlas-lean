/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CompetitionNumber
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace CompetitionNumberTest
open SimpleGraph SimpleGraph.Competition

private abbrev square := cycleGraph 4
private def rank : Fin 4 ⊕ Fin 2 → ℕ := Sum.elim Fin.val (fun i => 4 + i.val)

-- The first two original vertices serve as no one's prey. The other two original vertices
-- and the two fresh vertices serve one edge each, in topological order.
private def prey : Fin 4 ⊕ Fin 2 → Finset (Fin 4)
  | .inl v => if v = 2 then {0, 1} else if v = 3 then {1, 2} else ∅
  | .inr i => if i = 0 then {2, 3} else {0, 3}

example : check (G := square) rank prey = true := by decide +kernel
example : Realizes square 2 := realizes_iff_certificate.mpr
  ⟨rank, prey, (check_iff rank prey).mp (by decide +kernel)⟩

-- The same prey sets with a constant rank cannot certify acyclicity. Adding a third
-- predator to the last set would create a diagonal of the square, so also fails.
example : check (G := square) (fun _ => 0) prey = false := by decide +kernel
example : check (G := square) rank
    (fun z => if z = .inr 1 then {0, 2, 3} else prey z) = false := by decide +kernel

private theorem square_edges : square.edgeSet.ncard = 4 := by
  rw [Set.ncard_eq_toFinset_card']; decide +kernel
private theorem square_free : square.CliqueFree 3 := by
  change ∀ s : Finset (Fin 4), ¬square.IsNClique 3 s
  decide +kernel
example : number square = 2 := by
  rw [roberts (G := square) connected_cycleGraph_add_one square_free, square_edges]; simp
example : ¬Realizes square 1 := by
  rw [realizes_iff_count (G := square) connected_cycleGraph_add_one square_free, square_edges]; simp

-- A tree, a complete bipartite graph and a complete graph with a triangle.
example : number (pathGraph 4) = 1 := tree_number (isTree_pathGraph_add_one 3)
example : number (completeBipartiteGraph (Fin 2) (Fin 3)) = 3 := by
  rw [complete_bipartite_number]; simp
example : number (⊤ : SimpleGraph (Fin 3)) = 1 := complete_number _

-- A directed 3-cycle has no shared out-neighbors. Its competition graph is edgeless,
-- but the relation itself is not an acyclic realization.
private def arcs (x y : Fin 3) := y = x + 1
example : graph (⟨arcs⟩ : Digraph (Fin 3)) = ⊥ := by
  ext i j; change (i ≠ j ∧ ∃ z, arcs i z ∧ arcs j z) ↔ False
  unfold arcs; revert i j; decide +kernel
example : Relation.TransGen arcs 0 0 :=
  ((Relation.TransGen.single (r := arcs) (a := 0) (b := 1) rfl).tail
    (c := 2) rfl).tail rfl

end CompetitionNumberTest
