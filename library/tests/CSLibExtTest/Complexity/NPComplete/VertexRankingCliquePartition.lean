/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.VertexRankingCliquePartition

/-! # Sharing a rank on two singleton cliques -/

open MetaMathlibExt.Complexity.NPComplete.VertexRanking

example (G : SimpleGraph (Fin 2)) : (∃ c : Fin 2 → Fin 1, IsVertexRanking G c) ↔ ¬G.Adj 0 1 := by
  have h : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  rw [exists_vertexRanking_iff_of_clique_partition (L := {0}) (r := 1)
    (by simp) (by rw [h]; simp) (by simp), h]
  constructor
  · rintro ⟨A, ha, B, hb, ca, cb, he⟩
    have ea := Finset.eq_of_subset_of_card_le ha (by simp [ca])
    have eb := Finset.eq_of_subset_of_card_le hb (by simp [cb])
    exact he _ (by simp [ea]) _ (by simp [eb])
  · exact fun he => ⟨{0}, by simp, {1}, by simp, by simp, by simp, by simpa using he⟩

example : ∃ c : Fin 0 → Fin 0, IsVertexRanking ⊥ c := by
  rw [exists_vertexRanking_iff_of_clique_partition (L := ∅) (r := 0)
    (by simp) (by simp) (by simp)]
  exact ⟨∅, by simp, ∅, by simp, by simp⟩
