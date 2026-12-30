/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Combinatorics.Pigeonhole

/-!
# A counterexample to Erdős Problem 613

For `n = 5`, take the disjoint union of the joins of a five-vertex independent set with
`K₂` and with `K₃`, respectively, and add a universal vertex. This gives 16 vertices and
44 edges. If the universal vertex does not have five neighbours of its own colour, one of
the two blocks has at least six vertices of the other colour. One of these belongs to the
clique of that block and sees the other five. In a union with a bipartite graph, these
monochromatic edges must all be in the other graph.

## References

* Oleg Pikhurko, *Size Ramsey numbers of stars versus 3-chromatic graphs*, Combinatorica
  21(3) (2001), 403–412, §2, proof of Theorem 1(1), in particular `n = 2 + 3` on p. 405.
  https://pikhurko.github.io/E/Pikhurko01c.pdf
* Terence Tao independently formalized the edge-colouring argument for the same witness:
  https://www.erdosproblems.com/forum/thread/613#post-1678.

Source: T. F. Bloom, Erdős Problems, Problem #613, https://www.erdosproblems.com/613 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006951 (`EP-613`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.BipartitePlusLowDegreeErdosProblem613Wanted

open Finset SimpleGraph

/-- Erdős Problem 613 (Faudree's conjecture, in Erdős' form): for `n ≥ 3`, every graph with exactly
`C(2n+1, 2) - C(n, 2) - 1` edges is the union of a bipartite graph and a graph of maximum degree
less than `n`. -/
def bipartitePlusLowDegreeDecomposition : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
    G.edgeSet.ncard = (2 * n + 1).choose 2 - n.choose 2 - 1 →
      ∃ B D : SimpleGraph (Fin m), G = B ⊔ D ∧ B.IsBipartite ∧
        ∀ v, (D.neighborSet v).ncard < n

/-- **Pikhurko's witness graph.** Vertex `0` is universal; the blocks `1` through `7` and `8`
through `15` each consist of a clique (the first two and first three vertices, respectively)
joined to five independent vertices. There are no edges between the blocks. -/
def pikhurko613Graph : SimpleGraph (Fin 16) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨
    (u.val ≤ 7 ∧ v.val ≤ 7 ∧ (u.val ≤ 2 ∨ v.val ≤ 2)) ∨
    (8 ≤ u.val ∧ 8 ≤ v.val ∧ (u.val ≤ 10 ∨ v.val ≤ 10)))
  symm := ⟨by
    intro u v h
    simpa only [ne_comm, and_assoc, and_comm, and_left_comm, or_assoc, or_comm,
      or_left_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel pikhurko613Graph.Adj := fun u v => by
  unfold pikhurko613Graph
  dsimp
  infer_instance

/-- **Neighbourhoods of Pikhurko's witness.** The hub sees all other vertices, each clique
vertex sees the hub and the rest of its block, and each independent vertex sees only the hub
and its block's clique. -/
theorem pikhurko613Graph_neighborFinset (v : Fin 16) :
    pikhurko613Graph.neighborFinset v =
      if v = 0 then univ.erase 0
      else if v.val ≤ 2 then (Icc 0 7).erase v
      else if v.val ≤ 7 then {0, 1, 2}
      else if v.val ≤ 10 then insert 0 ((Icc 8 15).erase v)
      else {0, 8, 9, 10} := by
  revert v
  decide +kernel

/-- **Edge count of Pikhurko's witness.** The two blocks contribute 11 and 18 edges and the
hub contributes 15, giving 44 edges. -/
theorem pikhurko613Graph_card_edgeFinset : pikhurko613Graph.edgeFinset.card = 44 := by
  decide +kernel

/-- **Two-colour obstruction of Pikhurko's witness.** Every two-colouring of its 16 vertices
has a vertex with at least five neighbours of its own colour. -/
theorem pikhurko613Graph_exists_monochromatic_neighbors (c : Fin 16 → Fin 2) :
    ∃ v, 5 ≤ ((pikhurko613Graph.neighborFinset v).filter (fun w => c w = c v)).card := by
  by_cases h : 5 ≤ #{w ∈ univ.erase 0 | c w = c 0}
  · exact ⟨0, by simpa only [pikhurko613Graph_neighborFinset, ↓reduceIte] using h⟩
  have hp := card_filter_add_card_filter_not (s := univ.erase (0 : Fin 16)) (c · = c 0)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hp
  -- One block has at least six vertices of the other colour, so one of them is in its clique.
  obtain ⟨b, -, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (t := univ) (n := 5)
    (s := {w ∈ univ.erase 0 | ¬ c w = c 0}) (f := fun w => decide (w.val ≤ 7))
    (fun _ _ => mem_univ _) (by rw [card_univ, Fintype.card_bool]; omega)
  obtain ⟨v, hv, hvl⟩ := not_subset.mp fun hs => hb.not_ge <| (card_le_card hs).trans
    (show #(if b then Icc 3 7 else Icc 11 15 : Finset (Fin 16)) ≤ 5 by cases b <;> decide)
  refine ⟨v, (Nat.le_sub_one_of_lt hb).trans <| (card_erase_of_mem hv).ge.trans <|
    card_le_card fun w hw => ?_⟩
  rw [mem_filter, mem_neighborFinset, pikhurko613Graph]
  cases b <;> simp [Fin.le_def] at hv hw hvl ⊢ <;> omega

/-- **Negation of Erdős Problem 613, as a statement.** It is not the case that for every natural
number $n \ge 3$, every simple graph $G$ on $\{0, \dots, m-1\}$, for any $m$, with exactly
$\binom{2n+1}{2} - \binom{n}{2} - 1$ edges is the union $G = B \cup D$ of a bipartite graph $B$ and
a graph $D$ on the same vertices in which every vertex has fewer than $n$ neighbours.

For `n = 5`, Pikhurko's graph with 44 edges is not the union of a bipartite graph and a graph of
maximum degree less than `5`.

Source: O. Pikhurko, Size Ramsey numbers of stars versus 3-chromatic graphs,
Combinatorica (2001), 403-412, p. 405, https://pikhurko.github.io/E/Pikhurko01c.pdf. -/
public theorem bipartitePlusLowDegreeDecomposition_refuted :
    ¬ bipartitePlusLowDegreeDecomposition := by
  classical
  intro h
  have hcount : pikhurko613Graph.edgeSet.ncard = (2 * 5 + 1).choose 2 - (5 : ℕ).choose 2 - 1 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← edgeFinset_card,
      pikhurko613Graph_card_edgeFinset]
    decide
  obtain ⟨B, D, hG, ⟨c⟩, hD⟩ := h 5 (by decide) 16 pikhurko613Graph hcount
  obtain ⟨v, hv⟩ := pikhurko613Graph_exists_monochromatic_neighbors c
  have hsub : (pikhurko613Graph.neighborFinset v).filter (fun w => c w = c v) ⊆
      D.neighborFinset v := by
    intro w hw
    obtain ⟨hw, hcolor⟩ := mem_filter.mp hw
    have ha := (mem_neighborFinset _ _ _).mp hw
    rw [hG, sup_adj] at ha
    exact (mem_neighborFinset _ _ _).mpr (ha.resolve_left (fun hb => c.valid hb hcolor.symm))
  have hdegree := hv.trans (card_le_card hsub)
  rw [card_neighborFinset_eq_degree, ← ncard_neighborSet] at hdegree
  exact (not_lt_of_ge hdegree) (hD v)

end MathlibExt.GraphTheory.BipartitePlusLowDegreeErdosProblem613Wanted
