/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matching.WeightedEdgeCover
meta import MathlibExt.Combinatorics.Matching.WeightedEdgeCover

/-! Weighted and cardinality optima differ, arbitrary zero-price ties, and isolated vertices. -/

namespace SimpleGraph.WeightedEdgeCover.Tests

open Finset

-- A star with an additional expensive leaf-to-leaf edge (the graph contains a triangle).
private def G : SimpleGraph (Fin 4) := fromRel (fun i j => i = 0 ∨ (i = 2 ∧ j = 3))
private instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs
  (Decidable (_ ≠ _ ∧ ((_ = 0 ∨ (_ = 2 ∧ _ = 3)) ∨ (_ = 0 ∨ (_ = 2 ∧ _ = 3)))))
private def e1 : G.edgeSet := ⟨s(0, 1),by decide⟩
private def e2 : G.edgeSet := ⟨s(0, 2),by decide⟩
private def e3 : G.edgeSet := ⟨s(0, 3),by decide⟩
private def e23 : G.edgeSet := ⟨s(2, 3),by decide⟩
private def edges := [e1,e2,e3,e23]
private theorem allG : ∀ e : G.edgeSet, e ∈ edges := by decide
private def cost (e : G.edgeSet) : ℤ := if e = e23 then 9 else 1
private def star : Finset G.edgeSet := {e1,e2,e3}
private def perfect : Finset G.edgeSet := {e1,e23}

-- A two-edge perfect matching is already a cover, but it costs ten. The minimum
-- weighted cover uses three edges and costs three. Certify the minimum independently
-- against each edge subset, not only against outputs of the solver.
private theorem optimum : IsLeast {z : ℤ | ∃ C : Finset G.edgeSet, Covers G C ∧
    ∑ e ∈ C, cost e = z} 3 := by
  refine ⟨⟨star,by unfold Covers; decide,by decide⟩,?_⟩
  rintro _ ⟨C,h,rfl⟩
  exact (by unfold Covers; decide : ∀ S : Finset G.edgeSet, Covers G S → 3 ≤ ∑ e ∈ S, cost e) C h

example : (∑ v, price G cost v) - G.lineGraph.maxIndepWeight (saving G cost) = 3 := by
  have h := isLeast_coverCost G cost (fun e => by simp only [cost]; split <;> decide)
    (by decide : ∀ v, ∃ u, G.Adj v u)
  exact h.unique optimum

private abbrev pair : SimpleGraph (Fin 2) := ⊤
private def pairEdge : pair.edgeSet := ⟨s(0, 1),by decide⟩
private def pairChoice (_ : Fin 2) : pair.edgeSet := pairEdge
private abbrev isolated : SimpleGraph (Fin 1) := ⊥
private abbrev noVertices : SimpleGraph (Fin 0) := ⊥

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def check : IO Unit := do
  require (solve G cost edges allG == some star) "minimum weight is not minimum edge count"
  require (star.card == 3 && perfect.card == 2 && (∑ e ∈ perfect, cost e) == 10)
    "maximum-cardinality matching is the wrong objective"
  require (G.lineGraph.maxIndepWeight (saving G cost) == 1 && saving G cost e23 == -7)
    "expensive matching edge has negative gain"
  require (bestMatching G cost [] == ∅ && G.lineGraph.maxIndepWeight (saving G cost) == 1)
    "an incomplete list can miss the matching that maximizes savings on the full graph"
  require ((bestMatching G cost edges).card == 1) "saving optimizer uses just one edge"
  require (solve G cost edges.reverse (fun e => List.mem_reverse.mpr (allG e)) == some star)
    "different tie order gives another valid completion"
  require (extend pair pairChoice ∅ == {pairEdge}) "one shared choice is not billed twice"
  require (pair.lineGraph.maxIndepWeight (saving pair fun _ => (0 : ℤ)) == 0)
    "empty matching optimal at zero price"
  require (solve isolated (fun _ => (0 : ℤ)) [] (by rintro ⟨e,he⟩; simp at he) == none)
    "isolated vertex infeasible"
  require (solve noVertices (fun _ => (0 : ℤ)) [] (by rintro ⟨e,he⟩; simp at he) == some ∅)
    "empty graph feasible"
  let k4 : SimpleGraph (Fin 4) := ⊤
  let neg := fun _ : k4.edgeSet => (-1 : ℤ)
  require ((∑ v, price k4 neg v) - k4.lineGraph.maxIndepWeight (saving k4 neg) == -4 &&
      (∑ e, neg e) == -6)
    "negative costs permit profitable redundant edges, so the formula need not hold"
  let allEdges : List k4.edgeSet := [⟨s(0, 1),by decide⟩,⟨s(0, 2),by decide⟩,
    ⟨s(0, 3),by decide⟩,⟨s(1, 2),by decide⟩,⟨s(1, 3),by decide⟩,⟨s(2, 3),by decide⟩]
  let result := solve k4 neg allEdges (by decide)
  require (result.map (fun C => ∑ e ∈ C, neg e) == some (-3))
    "with negative prices the reference solver can return a strictly suboptimal cover"

#eval check

end SimpleGraph.WeightedEdgeCover.Tests
