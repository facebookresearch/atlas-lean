/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.LeaflessBicyclic

/-!
# Tests for branch degrees in leafless bicyclic graphs

Each graph has a universal vertex at zero. Direct counts check the edge and
leaf conditions and exclude the other branch of the classification.
-/

open SimpleGraph

-- Two triangles sharing only vertex zero.
example :
    let G := fromRel fun i j : Fin 5 => i = 0 ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4)
    (∑ v, (G.degree v - 2)) = 2 ∧
      ∃ x, G.degree x = 4 ∧ ∀ v, v ≠ x → G.degree v = 2 := by
  intro G
  have hG : G.Connected := by
    refine G.connected_iff_exists_forall_reachable.mpr ⟨0, fun v => ?_⟩
    by_cases hv : 0 = v
    · subst v
      exact .rfl
    exact (show G.Adj 0 v from ⟨hv, Or.inl (Or.inl rfl)⟩).reachable
  have hE : G.edgeFinset.card = Fintype.card (Fin 5) + 1 := by
    unfold G
    decide
  have hd : ∀ v, G.degree v ≠ 1 ∧ G.degree v ≠ 3 := by
    unfold G
    decide
  obtain ⟨hs, h | ⟨x, _, _, hx, _, _⟩⟩ :=
    branch_degrees_of_leafless_bicyclic hG hE (fun v => (hd v).1)
  · exact ⟨hs, h⟩
  · exact ((hd x).2 hx).elim

-- Two triangles sharing the edge between zero and one, giving three simple cycles.
example :
    let G := fromRel fun i _ : Fin 4 => i = 0 ∨ i = 1
    (∑ v, (G.degree v - 2)) = 2 ∧
      ∃ x y, x ≠ y ∧ G.degree x = 3 ∧ G.degree y = 3 ∧
        ∀ v, v ≠ x → v ≠ y → G.degree v = 2 := by
  intro G
  have hG : G.Connected := by
    refine G.connected_iff_exists_forall_reachable.mpr ⟨0, fun v => ?_⟩
    by_cases hv : 0 = v
    · subst v
      exact .rfl
    exact (show G.Adj 0 v from ⟨hv, Or.inl (Or.inl rfl)⟩).reachable
  have hE : G.edgeFinset.card = Fintype.card (Fin 4) + 1 := by
    unfold G
    decide
  have hd : ∀ v, G.degree v ≠ 1 ∧ G.degree v ≠ 4 := by
    unfold G
    decide
  obtain ⟨hs, ⟨x, hx, _⟩ | h⟩ :=
    branch_degrees_of_leafless_bicyclic hG hE (fun v => (hd v).1)
  · exact ((hd x).2 hx).elim
  · exact ⟨hs, h⟩
