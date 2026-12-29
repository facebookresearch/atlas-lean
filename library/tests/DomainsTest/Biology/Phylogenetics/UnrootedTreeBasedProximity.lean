/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.UnrootedTreeBasedProximity

open SimpleGraph Domains.Biology.Phylogenetics.UnrootedNetwork

namespace Domains.Biology.Phylogenetics.UnrootedNetworkTest

/-- The single edge on two vertices: both vertices are leaves. -/
local notation "edge2" => (⊤ : SimpleGraph (Fin 2))

private theorem edge2_isTree : IsTree edge2 :=
  ⟨connected_top, IsAcyclic.of_card_le_two (by simp)⟩

private theorem leaves_edge2 : leaves edge2 = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  change ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard = 1
  rw [neighborSet_top, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ### The hypotheses of the four-measure theorem can be met -/

-- The single edge is an unrooted phylogenetic network with two leaves, and it is proper: every
-- vertex is a leaf, so every component left by a deletion contains one.
example : IsNetwork edge2 :=
  ⟨connected_top, fun v hv => absurd (leaves_edge2 ▸ Set.mem_univ v) hv⟩

example : 2 ≤ (leaves edge2).ncard := by
  rw [leaves_edge2, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

example : IsProper edge2 := by
  refine ⟨fun e _ c => ?_, fun v _ c => ?_⟩
  · obtain ⟨x, hx⟩ := Quot.exists_rep c
    exact ⟨x, leaves_edge2 ▸ Set.mem_univ x, hx⟩
  · obtain ⟨x, hx⟩ := Quot.exists_rep c
    exact ⟨x, leaves_edge2 ▸ Set.mem_univ (x : Fin 2), hx⟩

/-! ### The measures of the single edge -/

-- It is tree-based (it is its own support tree), and its tier, `ℓ`, `τ` and `p` are all `0`.
example : IsTreeBased edge2 := ⟨edge2, le_rfl, edge2_isTree, rfl⟩

example : tier edge2 = 0 := (tier_eq_zero_iff connected_top).mpr edge2_isTree

example : spanningTreeLeafExcess edge2 = 0 :=
  (isTreeBased_iff_spanningTreeLeafExcess_eq_zero connected_top).mp
    ⟨edge2, le_rfl, edge2_isTree, rfl⟩

example : minSupportTier edge2 = 0 :=
  (isTreeBased_iff_minSupportTier_eq_zero connected_top).mp ⟨edge2, le_rfl, edge2_isTree, rfl⟩

-- The whole edge as one path is an ordered path partition; so is each vertex on its own.
private theorem isOrderedPathPartition_edge2 : IsOrderedPathPartition edge2 [[0, 1]] := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro π hπ
    simp only [List.mem_singleton] at hπ
    subst hπ
    exact ⟨by simp, by decide, by simp⟩
  · intro i hi hpos
    simp at hi
    omega

example : IsOrderedPathPartition edge2 [[0], [1]] := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro π hπ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl <;> exact ⟨by simp, by simp, by simp⟩
  · intro i hi hpos
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl : i = 1 := by omega
    exact ⟨1, by simp, 0, by simp, by simp⟩

example : pathPartitionExcess edge2 = 0 := by
  have h1 : sInf {k | ∃ ps, IsOrderedPathPartition edge2 ps ∧ ps.length = k} ≤ 1 :=
    Nat.sInf_le ⟨[[0, 1]], isOrderedPathPartition_edge2, rfl⟩
  have h2 : (leaves edge2).ncard = 2 := by
    rw [leaves_edge2, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [pathPartitionExcess, h2]
  omega

/-! ### Attaching leaves -/

-- One leaf on the edge `{0, 1}`: the subdivision vertex is adjacent to the new leaf and to both
-- ends, and the edge itself is gone.
example : (attachLeaves edge2 [s(0, 1)]).Adj (.inr (0, false)) (.inr (0, true)) := by
  simp [attachLeaves, fromRel_adj]

example : ¬ (attachLeaves edge2 [s(0, 1)]).Adj (.inl 0) (.inl 1) := by
  simp [attachLeaves, fromRel_adj]

example (u : Fin 2) : (attachLeaves edge2 [s(0, 1)]).Adj (.inl u) (.inr (0, false)) := by
  set e : Sym2 (Fin 2) := s(0, 1) with he
  have hout : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
  have hu : u ∈ e := by fin_cases u <;> simp [he]
  rw [← hout, Sym2.mem_iff] at hu
  rw [attachLeaves, fromRel_adj]
  refine ⟨by simp, Or.inl ?_⟩
  rcases hu with h | h
  · exact Or.inl ⟨h, fun i _ => Fin.zero_le i⟩
  · refine Or.inr ⟨h, fun i _ => ?_⟩
    rw [Fin.le_iff_val_le_val]
    have := i.2
    simp only [List.length_cons, List.length_nil] at this
    simp only [Fin.val_zero]
    omega

-- Two leaves on the edge `{0, 1}`: the two subdivision vertices are adjacent, the endpoint where
-- the chain starts is adjacent to the first of them and not to the second, and the other
-- endpoint is adjacent to the second.
private theorem out_fst_ne_out_snd :
    (Quot.out s((0 : Fin 2), 1)).1 ≠ (Quot.out s((0 : Fin 2), 1)).2 := by
  intro h
  have hout : s((Quot.out s((0 : Fin 2), 1)).1, (Quot.out s((0 : Fin 2), 1)).2) =
      s((0 : Fin 2), 1) := Quot.out_eq _
  rw [h, Sym2.eq_iff] at hout
  rcases hout with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact absurd (h0.symm.trans h1) (by decide)

example : (attachLeaves edge2 [s(0, 1), s(0, 1)]).Adj (.inr (0, false)) (.inr (1, false)) := by
  rw [attachLeaves, fromRel_adj]
  refine ⟨by simp, Or.inl ⟨by decide, rfl, fun i h0 h1 => ?_⟩⟩
  rw [Fin.lt_def] at h0 h1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  omega

example : (attachLeaves edge2 [s(0, 1), s(0, 1)]).Adj
    (.inl (Quot.out s((0 : Fin 2), 1)).1) (.inr (0, false)) := by
  rw [attachLeaves, fromRel_adj]
  exact ⟨by simp, Or.inl (Or.inl ⟨rfl, fun i _ => Fin.zero_le i⟩)⟩

example : ¬ (attachLeaves edge2 [s(0, 1), s(0, 1)]).Adj
    (.inl (Quot.out s((0 : Fin 2), 1)).1) (.inr (1, false)) := by
  rw [attachLeaves, fromRel_adj]
  rintro ⟨-, (⟨-, h⟩ | ⟨h, -⟩) | h⟩
  · exact absurd (h 0 rfl) (by decide)
  · exact out_fst_ne_out_snd h
  · exact h

example : (attachLeaves edge2 [s(0, 1), s(0, 1)]).Adj
    (.inl (Quot.out s((0 : Fin 2), 1)).2) (.inr (1, false)) := by
  rw [attachLeaves, fromRel_adj]
  refine ⟨by simp, Or.inl (Or.inr ⟨rfl, fun i _ => ?_⟩)⟩
  rw [Fin.le_iff_val_le_val]
  have := i.2
  simp only [List.length_cons, List.length_nil] at this
  simp only [Fin.val_one]
  omega

end Domains.Biology.Phylogenetics.UnrootedNetworkTest
