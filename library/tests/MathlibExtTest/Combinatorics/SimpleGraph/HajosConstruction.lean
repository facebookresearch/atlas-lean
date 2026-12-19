/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.HajosConstruction

open SimpleGraph

private abbrev triangle := (⊤ : SimpleGraph (Fin 3))

private lemma triangle_constructible : triangle.IsHajosConstructible 3 := .complete (by simp)

-- Join two triangles along the chosen ends of their 0–1 edges.
private noncomputable abbrev J := triangle.hajosJoin triangle 0 1 0 1

private lemma J_constructible : J.IsHajosConstructible 3 :=
  triangle_constructible.join triangle_constructible (by decide) (by decide)

example : 3 ≤ J.chromaticNumber := J_constructible.le_chromaticNumber

-- The two unglued ends are adjacent in the join. The shared vertex is no longer adjacent
-- to either one, so identifying it with the left unglued end is a legal next step.
private abbrev S : Set (Fin 3 ⊕ Fin 3) := {Sum.inl 0, Sum.inr 0}ᶜ
private abbrev leftEnd : Option S := some ⟨Sum.inl 1, by decide⟩
private abbrev rightEnd : Option S := some ⟨Sum.inr 1, by decide⟩

example : J.Adj leftEnd rightEnd := by
  apply (contractOutside_adj_some ..).mpr
  exact Or.inr ((edge_adj ..).mpr (by simp))

example : (J.contractOutside ({leftEnd, none}ᶜ)).IsHajosConstructible 3 := by
  apply J_constructible.identify (by decide)
  unfold J hajosJoin leftEnd
  rw [contractOutside_adj_none]
  rintro ⟨w, hw, ha⟩
  have hw' : w = Sum.inl 0 ∨ w = Sum.inr 0 := by
    simpa only [Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] using hw
  rcases hw' with rfl | rfl <;> simp [sum_adj, edge_adj] at ha

-- At equality the characterization still produces a (not necessarily induced) subgraph.
example : ∃ H : triangle.Subgraph, H.coe.IsHajosConstructible 3 :=
  (triangle.le_chromaticNumber_iff_exists_hajosConstructible 3).mp (by simp [chromaticNumber_top])

-- The zero threshold also includes the graph with no vertices.
example : ∃ H : (⊥ : SimpleGraph Empty).Subgraph, H.coe.IsHajosConstructible 0 :=
  ((⊥ : SimpleGraph Empty).le_chromaticNumber_iff_exists_hajosConstructible 0).mp (by simp)
