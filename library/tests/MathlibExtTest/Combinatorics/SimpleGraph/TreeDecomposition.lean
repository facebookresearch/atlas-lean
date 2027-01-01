/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition
public import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

@[expose] public section

namespace MathlibExtTest.Combinatorics.SimpleGraph.TreeDecomposition

open _root_.SimpleGraph

-- tw(K₄) = 3: at most 3 ...
example : (⊤ : SimpleGraph (Fin 4)).HasTreewidthAtMost 3 :=
  hasTreewidthAtMost_top_iff.mpr (by simp)

-- ... and not at most 2.
example : ¬(⊤ : SimpleGraph (Fin 4)).HasTreewidthAtMost 2 := by
  rw [hasTreewidthAtMost_top_iff]
  simp

-- The graph with no vertices has tree-width at most every k (its tree-width is -1).
example (G : SimpleGraph (Fin 0)) (k : ℕ) : G.HasTreewidthAtMost k :=
  hasTreewidthAtMost_of_encard_le G (by simp)

-- A path on five vertices is a tree, so it has tree-width exactly one.
example : (pathGraph 5).HasTreewidthAtMost 1 :=
  (isTree_pathGraph.mpr (by decide)).hasTreewidthAtMost_one

example : ¬(pathGraph 5).HasTreewidthAtMost 0 :=
  not_hasTreewidthAtMost_zero_of_adj (u := 0) (v := 1) (by simp [pathGraph_adj])

-- Every clique of a decomposed graph lies in a bag.
example (G : SimpleGraph (Fin 6)) (D : G.TreeDecomposition) (K : Finset (Fin 6))
    (hK : ∀ u ∈ K, ∀ w ∈ K, u ≠ w → G.Adj u w) : ∃ t, (K : Set (Fin 6)) ⊆ D.bag t :=
  D.exists_bag_superset K hK

-- Singleton bags on an infinite star suffice for infinitely many isolated vertices.
example : (⊥ : SimpleGraph ℕ).treewidth = 0 := by
  refine le_antisymm ?_ bot_le
  unfold treewidth
  refine iInf₂_le_of_le 0 ⟨ℕ, starGraph 0, fun t => {t}, isTree_starGraph _,
    fun t => ⟨Set.singleton_nonempty _, by simp⟩, ?_, by simp⟩ (by simp)
  intro v
  rw [show {t : ℕ | v ∈ ({t} : Set ℕ)} = {v} by ext; simp [eq_comm]]
  exact Connected.of_subsingleton

-- One edge requires a bag of size two, and that bag suffices.
example : (⊤ : SimpleGraph (Fin 2)).treewidth = 1 := by
  unfold treewidth
  apply le_antisymm
  · refine iInf₂_le_of_le 1 ⟨Unit, ⊥, fun _ => Set.univ, IsTree.of_subsingleton,
      fun _ => ⟨Set.univ_nonempty, by simp; decide⟩, ?_, by simp⟩ (by simp)
    intro v
    rw [connected_iff]
    exact ⟨Preconnected.of_subsingleton, ⟨⟨(), Set.mem_univ v⟩⟩⟩
  · refine le_iInf₂ fun k ⟨_, _, bag, _, hb, _, he⟩ => ?_
    obtain ⟨t, h₀, h₁⟩ := he 0 1 (by simp)
    have h : ({0, 1} : Set (Fin 2)).encard ≤ k + 1 :=
      (Set.encard_le_encard (Set.insert_subset h₀ (Set.singleton_subset_iff.mpr h₁))).trans (hb t).2
    rw [Set.encard_pair (by decide)] at h
    exact_mod_cast Nat.le_of_succ_le_succ (show 2 ≤ k + 1 by exact_mod_cast h)

-- Every finite clique must fit in a single bag, so no finite bound works here.
example : (⊤ : SimpleGraph ℕ).treewidth = ⊤ := by
  classical
  apply top_unique
  unfold treewidth
  refine le_iInf₂ fun k ⟨ι, T, bag, hT, hb, hc, he⟩ => ?_
  let occ (v : ℕ) := {t | v ∈ bag t}
  have pair (v w : ℕ) : (occ v ∩ occ w).Nonempty := by
    rcases eq_or_ne v w with rfl | h
    · obtain ⟨⟨t, ht⟩⟩ := (hc v).nonempty
      exact ⟨t, ht, ht⟩
    · exact he v w (by simpa using h)
  obtain ⟨t, ht⟩ := hT.exists_forall_mem_of_pairwise_inter_nonempty
    ((Finset.range (k + 2)).image occ)
    (by simp only [Finset.forall_mem_image]; exact fun v _ => hc v)
    (by simp only [Finset.forall_mem_image]; exact fun v _ w _ => pair v w)
  have hsub : (↑(Finset.range (k + 2)) : Set ℕ) ⊆ bag t :=
    fun v hv => ht (occ v) (Finset.mem_image_of_mem occ hv)
  have h := (Set.encard_le_encard hsub).trans (hb t).2
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at h
  exact False.elim (Nat.not_succ_le_self (k + 1) (by exact_mod_cast h))

end MathlibExtTest.Combinatorics.SimpleGraph.TreeDecomposition
