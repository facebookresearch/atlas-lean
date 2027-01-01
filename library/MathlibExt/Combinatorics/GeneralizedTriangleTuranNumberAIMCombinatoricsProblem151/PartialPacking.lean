/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.NormNum
public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151.Design

/-!
# Four-faces of five-uniform packings

Within seven points the complements of distinct blocks are disjoint pairs. Counting the
seven-sets containing each block therefore also bounds packings on eight to ten points.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

namespace FiveTriangle

open Finset

variable {α : Type*} [DecidableEq α] {s : Finset α} {D : Finset (Finset α)}

omit [DecidableEq α] in
lemma Packing.disjoint (h : Packing s D) :
    (D : Set (Finset α)).PairwiseDisjoint (powersetCard 4) := by
  intro B hB C hC hne
  refine disjoint_left.mpr fun T hb hc => hne ?_
  obtain ⟨ht, ht'⟩ := mem_powersetCard.mp hb
  exact h.2 B hB C hC T ht' ht (mem_powersetCard.mp hc).1

lemma Packing.faces_subset (h : Packing s D) : faces D ⊆ s.powersetCard 4 := by
  intro T ht
  obtain ⟨B, hb, hT⟩ := mem_biUnion.mp ht
  exact powersetCard_mono (h.1 B hb).1 hT

lemma Packing.card_faces (h : Packing s D) : (faces D).card = D.card * 5 := by
  rw [faces, card_biUnion h.disjoint]
  calc
    _ = ∑ _B ∈ D, 5 := by
      refine sum_congr rfl fun B hb => ?_
      rw [card_powersetCard, (h.1 B hb).2]
      decide
    _ = _ := by simp

private lemma on_seven (h : Packing s D) (U : Finset α) (hu : U.card = 7) :
    (D.filter (· ⊆ U)).card ≤ 3 := by
  let F := D.filter (· ⊆ U)
  have hd : (F : Set (Finset α)).PairwiseDisjoint (fun B => U \ B) := by
    intro B hb C hc hne
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    obtain ⟨hc, hc'⟩ := mem_filter.mp hc
    refine disjoint_left.mpr fun i hi hj => ?_
    have hsub : B ∪ C ⊆ U.erase i := by
      intro j hmem
      obtain ⟨hiu, hib⟩ := mem_sdiff.mp hi
      exact mem_erase.mpr ⟨by
        rintro rfl
        exact (mem_union.mp hmem).elim hib (mem_sdiff.mp hj).2,
        union_subset hb' hc' hmem⟩
    have hsize := card_le_card hsub
    rw [card_erase_of_mem (mem_sdiff.mp hi).1, hu] at hsize
    have hinter := card_union_add_card_inter B C
    rw [(h.1 B hb).2, (h.1 C hc).2] at hinter
    obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (s := B ∩ C) (show 4 ≤ (B ∩ C).card by omega)
    exact hne (h.2 B hb C hc T ht (hT.trans inter_subset_left) (hT.trans inter_subset_right))
  have hsub : F.biUnion (fun B => U \ B) ⊆ U := by
    intro i hi
    obtain ⟨B, _, hB⟩ := mem_biUnion.mp hi
    exact (mem_sdiff.mp hB).1
  have hcard := card_le_card hsub
  rw [card_biUnion hd, hu] at hcard
  have he : (∑ B ∈ F, (U \ B).card) = F.card * 2 := by
    calc
      _ = ∑ _B ∈ F, 2 := by
        refine sum_congr rfl fun B hb => ?_
        obtain ⟨hb, hbu⟩ := mem_filter.mp hb
        rw [card_sdiff_of_subset hbu, hu, (h.1 B hb).2]
      _ = _ := by simp
  change F.card ≤ 3
  omega

omit [DecidableEq α] in
lemma Packing.sevens (h : Packing s D) :
    D.card * (s.card - 5).choose 2 ≤ s.card.choose 7 * 3 := by
  classical
  rw [← card_powersetCard]
  apply card_mul_le_card_mul (fun B U => B ⊆ U)
  · intro B hb
    change _ ≤ ((s.powersetCard 7).filter (B ⊆ ·)).card
    rw [card_filter_powersetCard_subset B s 7 (h.1 B hb).1 (by rw [(h.1 B hb).2]; decide),
      (h.1 B hb).2]
  · exact fun U hu => on_seven h U (mem_powersetCard.mp hu).2

lemma pack_full {D : Finset (Finset (Fin 11))} (h : Packing univ D) (he : 66 ≤ D.card) :
    IsSteinerSystem 4 5 11 D := by
  have heq := eq_of_subset_of_card_le h.faces_subset (by
    rw [card_powersetCard, card_univ, Fintype.card_fin, h.card_faces]
    norm_num [Nat.choose]
    omega)
  refine ⟨fun B hb => (h.1 B hb).2, fun T ht => ?_⟩
  obtain ⟨B, hb, hT⟩ := mem_biUnion.mp (show T ∈ faces D by
    rw [heq]; exact mem_powersetCard.mpr ⟨subset_univ _, ht⟩)
  have hsub := (mem_powersetCard.mp hT).1
  exact ⟨B, ⟨hb, hsub⟩, fun C hc => h.2 C hc.1 B hb T ht hc.2 hsub⟩

private def cyclicBlocks : List (List (Fin 11)) :=
  let bases : List (List (Fin 11)) := [
    [0, 1, 2, 3, 5], [0, 1, 2, 6, 9], [0, 1, 2, 7, 8],
    [0, 1, 3, 4, 7], [0, 1, 3, 6, 8], [0, 1, 5, 7, 9]]
  (List.finRange 11).flatMap fun i => bases.map fun B => B.map (· + i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
-- The kernel checks all 2,145 pairs of distinct positions in the list.
private lemma cyclic_check : cyclicBlocks.length = 66 ∧
    (∀ B ∈ cyclicBlocks, B.Nodup ∧ B.length = 5) ∧
    cyclicBlocks.Pairwise (fun B C => (B.filter fun i => i ∈ C).length ≤ 3) := by
  decide +kernel

/-- A Steiner system on eleven points with block size five and strength four exists. -/
theorem design_exists : ∃ D, IsSteinerSystem 4 5 11 D := by
  let L := cyclicBlocks.map List.toFinset
  have hu (B) (hb : B ∈ L) : B.card = 5 := by
    obtain ⟨b, hmem, rfl⟩ := List.mem_map.mp hb
    have hh := cyclic_check.2.1 b hmem
    exact (List.toFinset_card_of_nodup hh.1).trans hh.2
  let R := fun B C : Finset (Fin 11) => (B ∩ C).card ≤ 3
  have hR : L.Pairwise R := by
    rw [show L = cyclicBlocks.map List.toFinset from rfl, List.pairwise_map]
    refine cyclic_check.2.2.imp ?_
    intro B C h
    have hs : B.toFinset ∩ C.toFinset ⊆ (B.filter fun i => i ∈ C).toFinset := by
      intro i hi
      simpa only [mem_inter, List.toFinset_filter, decide_eq_true_eq, mem_filter,
        List.mem_toFinset] using hi
    exact ((card_le_card hs).trans (List.toFinset_card_le _)).trans h
  have hn : L.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    apply hR.imp_of_mem
    intro B C hb hc he heq
    subst C
    simp [R, hu B hb] at he
  have hr : Std.Symm R := ⟨fun B C h => by unfold R at *; rwa [inter_comm]⟩
  refine ⟨L.toFinset, pack_full ?_ ?_⟩
  · refine ⟨fun B hb => ⟨subset_univ _, hu B (List.mem_toFinset.mp hb)⟩, ?_⟩
    intro B hb C hc T ht htb htc
    by_contra hne
    have h := hR.forall (List.mem_toFinset.mp hb) (List.mem_toFinset.mp hc) hne
    have he := card_le_card (subset_inter htb htc)
    unfold R at h
    omega
  · rw [List.toFinset_card_of_nodup hn, show L = cyclicBlocks.map List.toFinset from rfl,
      List.length_map, cyclic_check.1]

end FiveTriangle

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
