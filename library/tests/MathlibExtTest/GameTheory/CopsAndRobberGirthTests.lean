/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CopsAndRobberGirth
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Tests for the robber against cops on graphs of girth at least 5

The example takes the Petersen graph on the vertices $0, \dots, 9$: the outer cycle
$0, 1, 2, 3, 4$, the inner pentagram joining $5 + k$ to $5 + ((k + 2) \bmod 5)$, and the spokes
joining $k$ to $5 + k$. Every vertex has degree $3$, two adjacent vertices have no common neighbor
and two distinct nonadjacent vertices have exactly one, so the graph has no cycle of length $3$ or
$4$; the robber escapes $2$ cops. No example assumes a hypothesis.
-/

namespace MetaMathlibExt.CopsAndRobberGirth

open Finset SimpleGraph

-- Adjacency in the Petersen graph.
private def petersenAdj (v w : Fin 10) : Bool :=
  if v.val < 5 ∧ w.val < 5 then (v.val + 1) % 5 == w.val || (w.val + 1) % 5 == v.val
  else if 5 ≤ v.val ∧ 5 ≤ w.val then
    (v.val - 5 + 2) % 5 == w.val - 5 || (w.val - 5 + 2) % 5 == v.val - 5
  else v.val + 5 == w.val || w.val + 5 == v.val

-- The Petersen graph.
private def petersen : SimpleGraph (Fin 10) where
  Adj v w := petersenAdj v w
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel petersen.Adj :=
  fun v w => inferInstanceAs (Decidable (petersenAdj v w = true))

-- Every vertex has degree 3.
private theorem petersen_degree : ∀ v, petersen.degree v = 3 := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  decide

-- Distinct vertices have no common neighbor if adjacent and one otherwise.
private theorem petersen_common : ∀ v w : Fin 10, v ≠ w →
    #(petersen.neighborFinset v ∩ petersen.neighborFinset w) =
      if petersen.Adj v w then 0 else 1 := by
  simp only [neighborFinset_eq_filter]
  decide

-- The Petersen graph has girth at least 5.
private theorem petersen_girth : 5 ≤ petersen.egirth := by
  rw [le_egirth]
  intro u p hp
  change (↑(5 : ℕ) : ℕ∞) ≤ ↑p.length
  rw [ENat.natCast_le_natCast]
  by_contra! h
  have hlen := hp.three_le_length
  have mem_common {a b c} (hac : petersen.Adj a c) (hbc : petersen.Adj b c) :
      c ∈ petersen.neighborFinset a ∩ petersen.neighborFinset b := by
    simp [hac, hbc]
  rcases (show p.length = 3 ∨ p.length = 4 by omega) with h3 | h4
  · obtain ⟨f⟩ := (cycleGraph_isContained_iff (by decide : 2 < 3)).2 ⟨u, p, hp, h3⟩
    have edge (j l : Fin 3) (hjl : (cycleGraph 3).Adj j l) := f.toHom.map_rel hjl
    have h01 := edge 0 1 (by decide)
    have hpos := card_pos.mpr ⟨_, mem_common (edge 0 2 (by decide)) (edge 1 2 (by decide))⟩
    rw [petersen_common _ _ h01.ne] at hpos
    simp only [h01, ite_true, lt_self_iff_false] at hpos
  · obtain ⟨f⟩ := (cycleGraph_isContained_iff (by decide : 2 < 4)).2 ⟨u, p, hp, h4⟩
    have edge (j l : Fin 4) (hjl : (cycleGraph 4).Adj j l) := f.toHom.map_rel hjl
    have hc := petersen_common _ _ (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    have hle : #(petersen.neighborFinset (f 0) ∩ petersen.neighborFinset (f 2)) ≤ 1 :=
      hc.trans_le (by split <;> decide)
    exact f.injective.ne (by decide : (1 : Fin 4) ≠ 3) (card_le_one_iff.mp hle
      (mem_common (edge 0 1 (by decide)) (edge 2 1 (by decide)))
      (mem_common (edge 0 3 (by decide)) (edge 2 3 (by decide))))

/-- On the Petersen graph, of girth $5$ and with every degree $3$, the robber escapes $2$ cops. -/
example : RobberEscapes petersen 2 :=
  robberEscapes petersen petersen_girth (δ := 3) (by decide)
    (le_minDegree_of_forall_le_degree _ _ fun v => (petersen_degree v).ge)

end MetaMathlibExt.CopsAndRobberGirth
