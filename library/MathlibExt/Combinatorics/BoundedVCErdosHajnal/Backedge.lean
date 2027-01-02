/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Combinatorics.Digraph.TransitiveSubtournament

/-!
# Backedges of a tournament

A clique in the backedge graph follows the reverse vertex order and an independent set follows
the vertex order. Both therefore induce transitive subtournaments.
-/

namespace MathlibExt.Combinatorics.TournamentBackedge

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted

/-- The graph whose edges are the arcs directed from a larger vertex to a smaller one. -/
@[expose] public def graph {n : ℕ} (T : Fin n → Fin n → Prop) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ T j i) ∨ (j < i ∧ T i j)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun i => by simp⟩

/-- On a strictly increasing pair, backedge adjacency tests the reverse arc. -/
public theorem adj_iff_of_lt {n : ℕ} {T : Fin n → Fin n → Prop} {i j : Fin n} (h : i < j) :
    (graph T).Adj i j ↔ T j i := by simp [graph, h, h.not_gt]

/-- If a set is a clique or independent in a tournament's backedge graph, the original tournament
is transitive on that set. -/
public theorem transitiveOn_of_homogeneous {n : ℕ} {T : Fin n → Fin n → Prop} (ht : IsTournament T)
    {s : Finset (Fin n)} (hs : (graph T).IsClique s ∨ (graph T).IsIndepSet s) :
    IsTransitiveOn T s := by
  have orient {i j : Fin n} (h : i < j) : T i j ↔ ¬ T j i := ht.2 _ _ h.ne
  rcases hs with hc | hi
  · have revArc {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) : T i j ↔ j < i := by
      rcases lt_trichotomy i j with h | rfl | h
      · have hji := (adj_iff_of_lt h).mp (hc hi hj h.ne)
        simp [h.not_gt, orient h, hji]
      · simp [ht.1]
      · exact iff_of_true ((adj_iff_of_lt h).mp (hc hj hi h.ne)) h
    intro i hi j hj k hk hij hjk
    exact (revArc hi hk).mpr (((revArc hj hk).mp hjk).trans ((revArc hi hj).mp hij))
  · have fwdArc {i j : Fin n} (ha : i ∈ s) (hb : j ∈ s) : T i j ↔ i < j := by
      rcases lt_trichotomy i j with h | rfl | h
      · exact iff_of_true ((orient h).mpr fun he => hi ha hb h.ne ((adj_iff_of_lt h).mpr he)) h
      · simp [ht.1]
      · have he : ¬ T i j := fun e => hi hb ha h.ne ((adj_iff_of_lt h).mpr e)
        simp [he, h.not_gt]
    intro i ha j hb k hc hij hjk
    exact (fwdArc ha hc).mpr (((fwdArc ha hb).mp hij).trans ((fwdArc hb hc).mp hjk))

end MathlibExt.Combinatorics.TournamentBackedge
