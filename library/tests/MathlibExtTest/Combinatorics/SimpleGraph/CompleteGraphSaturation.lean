/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CompleteGraphSaturation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.NormNum

open SimpleGraph Finset

-- Two adjacent vertices joined to five independent vertices give a seven-vertex
-- K₄-saturated graph with only eleven edges. Vertices 5 and 6 are a missing edge;
-- together with vertices 0 and 1 they form a four-clique after adding it.
private abbrev core : Finset (Fin 7) := {0, 1}
private def book : SimpleGraph (Fin 7) := .fromRel fun u v => u ∈ core ∨ v ∈ core

private instance : DecidableRel book.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ≠ _ ∧ ((_ ∨ _) ∨ (_ ∨ _))))

private lemma book_adj (x y : Fin 7) : book.Adj x y ↔ x ≠ y ∧ (x ∈ core ∨ y ∈ core) := by
  simp only [book, fromRel_adj]; tauto

example : (completeGraph (Fin 4)).IsSaturated book ∧ book.edgeFinset.card = 11 ∧
    ¬book.Adj 5 6 ∧ (book ⊔ edge 5 6).IsNClique 4 {0, 1, 5, 6} := by
  have hb := isSaturated_split_of_adj (r := 4) (n := 7) (by decide) (by decide) core
    (by decide) book book_adj
  refine ⟨hb.1, hb.2.trans ((sat_completeGraph (n := 7) (r := 4) (by decide) (by decide)).1.trans
    (by decide)), by decide, ?_⟩
  refine ⟨?_, by decide⟩
  simp only [IsClique, Set.Pairwise, Finset.mem_coe, sup_adj, book_adj, edge_adj]
  decide

private lemma free_three (F : SimpleGraph (Fin 5)) : F.CliqueFree 3 ↔
    ∀ a b c, ¬(F.Adj a b ∧ F.Adj a c ∧ F.Adj b c) := by
  constructor
  · intro h a b c ht; exact h {a, b, c} (is3Clique_triple_iff.mpr ht)
  · intro h S hS
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hS
    exact h a b c ⟨hab, hac, hbc⟩

-- Saturated does not mean minimum: the pentagon is triangle-saturated but has five
-- edges, while the saturation number on five vertices is four.
example : (completeGraph (Fin 3)).IsSaturated (cycleGraph 5) ∧
    (completeGraph (Fin 3)).sat 5 < (cycleGraph 5).edgeFinset.card := by
  constructor
  · rw [isSaturated_iff_missing_edge]
    constructor
    · apply CliqueFree.free_top_fin
      rw [free_three]
      decide
    · intro x y hne hmiss
      have common : ∀ a b : Fin 5, a ≠ b → ¬(cycleGraph 5).Adj a b →
          ∃ c, (cycleGraph 5).Adj a c ∧ (cycleGraph 5).Adj b c := by decide
      obtain ⟨z, hx, hy⟩ := common x y hne hmiss
      apply mt cliqueFree_iff_free_top_fin.mpr
      apply IsNClique.not_cliqueFree (s := {x, y, z})
      exact is3Clique_triple_iff.mpr ⟨Or.inr ((adj_edge ..).mpr ⟨rfl, hne⟩), Or.inl hx, Or.inl hy⟩
  · rw [(sat_completeGraph (by decide : 2 ≤ 3) (by decide : 3 ≤ 5)).1]
    decide +kernel

-- The lower endpoint r = 2 has saturation number zero, including when r = n.
example (n : ℕ) (hn : 2 ≤ n) : (completeGraph (Fin 2)).sat n = 0 := by
  simpa using (sat_completeGraph (by decide) hn).1
