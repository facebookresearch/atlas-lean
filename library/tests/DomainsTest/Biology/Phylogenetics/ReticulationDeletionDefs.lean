/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ReticulationDeletionDefs

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Domains.Biology.Phylogenetics.ReticulationDeletion

-- A bridge on two vertices does not count as a nontrivial blob.
example (G : Digraph (Fin 2)) : level G = 0 := by
  have empty : {k | (blobsAt G k).Nonempty} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro k ⟨B, hB⟩
    have h : B.ncard ≤ 2 := by simpa using Set.ncard_le_card B
    exact (by decide : ¬ 3 ≤ 2) ((mem_blobsAt_iff.mp hB).2.1.trans h)
  rw [level_def, empty]
  exact csSup_empty

variable {m ℓ : ℕ} (N : LeafLabelled m ℓ)

-- Without reticulations there is no proper subnetwork, even for the unrestricted deck.
example (htree : ∀ v, ¬ IsReticulation N.val.1 v) : deck N (fun _ _ => True) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro P h
  obtain ⟨_, D, ⟨e, he⟩, _, harcs, _⟩ := mem_deck_iff.mp h
  exact htree e.2 (harcs e he).2

-- A single deletion omits both endpoints but keeps every leaf label.
example (P : Σ n, LeafLabelled n ℓ) (h : P ∈ deck N (fun D _ => D.ncard = 1)) :
    ∃ u v, N.val.1.Adj u v ∧ IsReticulation N.val.1 v ∧
      ∃ f : Fin P.1 ↪ Fin m, (∀ i, f (P.2.val.2.2 i) = N.val.2.2 i) ∧
        ∀ w, w ∈ Set.range f ↔ w ≠ u ∧ w ≠ v := by
  obtain ⟨_, D, _, _, harcs, hcard, f, hlab, hrange, _⟩ := mem_deck_iff.mp h
  obtain ⟨⟨u, v⟩, rfl⟩ := Set.ncard_eq_one.mp hcard
  exact ⟨u, v, (harcs _ rfl).1, (harcs _ rfl).2, f, hlab, by simpa using hrange⟩

-- In a network with exactly one maximum-level blob, an internal singleton suffices.
example (G : Digraph (Fin m)) (B : Set (Fin m)) (h : blobsAt G (level G) = {B})
    (u v : Fin m) (hu : u ∈ B) (hv : v ∈ B) : SelectsMaxBlobs G {(u, v)} := by
  rw [selectsMaxBlobs_iff, h]
  constructor
  · intro S hS
    obtain rfl : S = B := hS
    exact ⟨(u, v), ⟨rfl, hu, hv⟩, fun _ he => he.1⟩
  · simp [hu, hv]
