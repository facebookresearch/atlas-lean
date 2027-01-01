/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Counting
import Mathlib.Tactic.Linarith

/-!
# Common neighbors and regular triples in a graph with no four-clique

The common neighbors of an edge induce no edges, so its endpoints have at most the
independence number of the graph as common neighbors.
-/

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.RamseyTuranK4

variable {V : Type*} {G : SimpleGraph V}

/-- **Common neighbors of an edge.** In a graph with no four pairwise adjacent vertices, the
common neighbors of the two endpoints of any edge form an independent set. -/
public theorem isIndepSet_commonNeighbors (hG : G.CliqueFree 4) {x y : V} (hxy : G.Adj x y) :
    G.IsIndepSet (G.commonNeighbors x y) := by
  classical
  intro a ha b hb _ hab
  have ha' := G.mem_commonNeighbors.mp ha
  have hb' := G.mem_commonNeighbors.mp hb
  have htri : G.IsNClique 3 {y, a, b} := is3Clique_triple_iff.mpr ⟨ha'.2, hb'.2, hab⟩
  apply hG _ (htri.insert (a := x) ?_)
  simpa only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] using
    And.intro hxy (And.intro ha'.1 hb'.1)

variable [Finite V] [DecidableRel G.Adj]

private theorem card_trianglesAcross_le (hG : G.CliqueFree 4) (s t u : Finset V) :
    #((s ×ˢ t ×ˢ u).filter fun (x, y, z) ↦ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ≤
      #s * #t * G.indepNum := by
  classical
  simp only [card_filter, sum_product]
  calc
    _ ≤ ∑ x ∈ s, ∑ y ∈ t, G.indepNum := by
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
      by_cases hxy : G.Adj x y
      · simp only [hxy, true_and, ← card_filter]
        apply IsIndepSet.card_le_indepNum
        intro a ha b hb
        exact isIndepSet_commonNeighbors hG hxy (mem_filter.mp ha).2 (mem_filter.mp hb).2
      · simp [hxy]
    _ = _ := by simp [mul_assoc]

/-- **Independence number from a regular triangle.** In a finite graph with no four-clique,
let $S,T,U$ be vertex sets with $S$ and $T$ nonempty. If all three pairs are $r$-regular
of density at least $2r$, then $(1-2r)r^3 |U|$ is at most the independence number. -/
public theorem indepNum_ge_of_regularTriple (hG : G.CliqueFree 4) {s t u : Finset V} {r : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (dst : 2 * r ≤ G.edgeDensity s t) (ust : G.IsUniform r s t)
    (dsu : 2 * r ≤ G.edgeDensity s u) (usu : G.IsUniform r s u)
    (dtu : 2 * r ≤ G.edgeDensity t u) (utu : G.IsUniform r t u) :
    (1 - 2 * r) * r ^ 3 * #u ≤ G.indepNum := by
  have hc := G.triangle_counting' dst ust dsu usu dtu utu
  have hb := (Nat.cast_le (α := ℝ)).mpr (card_trianglesAcross_le hG s t u)
  push_cast at hb
  have hp : 0 < (#s : ℝ) * #t :=
    mul_pos (Nat.cast_pos.mpr hs.card_pos) (Nat.cast_pos.mpr ht.card_pos)
  apply le_of_mul_le_mul_right _ hp
  linarith only [hc.trans hb]

end MathlibExt.GraphTheory.RamseyTuranK4
