/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleBoundaryRight.Positions

@[expose] public section

namespace AlgebraicTopology.EilenbergZilber.Shuffle

variable {p q : ℕ}
private theorem mem_leftPositions_iff_not_mem_rightPositions_right
    (s : Shuffle p q) (k : Fin (p + q)) :
    k ∈ s.leftPositions ↔ k ∉ s.rightPositions := by
  constructor
  · intro hkLeft hkRight
    exact (mem_rightPositions_iff_not_mem_leftPositions s k).mp hkRight hkLeft
  · intro hkNotRight
    by_contra hkNotLeft
    exact hkNotRight
      ((mem_rightPositions_iff_not_mem_leftPositions s k).mpr hkNotLeft)

private theorem rightIndex_lt_rightHom_iff (t : Shuffle p q) (b : Fin q)
    (k : Fin (p + q + 1)) :
    b.val < (t.rightHom.toOrderHom k).val ↔
      (t.perm (Fin.natAdd p b)).val < k.val := by
  rw [rightHom_val_eq_card_filter_rightPositions]
  rw [rightPositions, Set.powersetCard.val_ofFinEmb]
  rw [Finset.filter_map, Finset.card_map]
  apply Fin.lt_card_filter_univ_iff_apply_of_imp
  intro i j hji hi
  change (t.perm (Fin.natAdd p i)).val < k.val at hi
  change (t.perm (Fin.natAdd p j)).val < k.val
  have hle := Fin.le_iff_val_le_val.mp (t.isShuffle.2.monotone hji)
  omega

theorem leftPositions_rightBoundaryShuffle (t : Shuffle p q)
    (b : Fin (q + 2)) :
    (rightBoundaryShuffle t b).leftPositions.val =
      Finset.map (finCongr (by omega)).toEmbedding
        (Finset.map (rightInsertedPosition t b).succAboveEmb
          t.leftPositions.val) := by
  classical
  let e : Fin (p + q + 1) ≃ Fin (p + (q + 1)) := finCongr (by omega)
  ext x
  change (x ∈ (rightBoundaryShuffle t b).leftPositions) ↔ _
  rw [mem_leftPositions_iff_not_mem_rightPositions_right]
  rw [rightBoundaryShuffle, rightPositions_ofRightPositions,
    mem_rightInsertedPositions_iff]
  change ¬(e (rightInsertedPosition t b) = x ∨
      ∃ k ∈ t.rightPositions,
        e ((rightInsertedPosition t b).succAbove k) = x) ↔ _
  simp only [Finset.mem_map]
  constructor
  · intro hx
    let x' : Fin (p + q + 1) := e.symm x
    have hxne : x' ≠ rightInsertedPosition t b := by
      intro h
      apply hx
      left
      rw [← h]
      exact e.apply_symm_apply x
    have hxrange : x' ∈ Set.range (rightInsertedPosition t b).succAbove := by
      rw [Fin.range_succAbove]
      simpa using hxne
    obtain ⟨y, hy⟩ := hxrange
    have hyNotRight : y ∉ t.rightPositions := by
      intro hyRight
      apply hx
      right
      refine ⟨y, hyRight, ?_⟩
      rw [hy]
      exact e.apply_symm_apply x
    have hyLeft : y ∈ t.leftPositions :=
      (mem_leftPositions_iff_not_mem_rightPositions_right t y).mpr hyNotRight
    refine ⟨(rightInsertedPosition t b).succAbove y, ?_, ?_⟩
    · exact ⟨y, hyLeft, rfl⟩
    · rw [hy]
      exact e.apply_symm_apply x
  · rintro ⟨z, ⟨y, hyLeft, rfl⟩, rfl⟩
    rintro (hInserted | ⟨k, hkRight, hk⟩)
    · exact (rightInsertedPosition t b).succAbove_ne y
        (e.injective hInserted).symm
    · have hsucc : (rightInsertedPosition t b).succAbove k =
          (rightInsertedPosition t b).succAbove y := e.injective hk
      have hky : k = y := Fin.succAbove_right_injective hsucc
      subst k
      exact (mem_leftPositions_iff_not_mem_rightPositions_right t y).mp
        hyLeft hkRight

private theorem card_filter_map_rightInsertedPosition (t : Shuffle p q) (b : Fin (q + 2))
    (k : Fin (p + q + 1)) (s : Finset (Fin (p + q))) :
    ((Finset.map (finCongr (by omega)).toEmbedding
        (s.map (rightInsertedPosition t b).succAboveEmb)).filter
      (fun x : Fin (p + (q + 1)) =>
        x.val < ((rightBoundaryIndex t b).succAbove (Fin.cast (by omega) k)).val)).card =
      (s.filter (fun x => x.val < k.val)).card := by
  rw [Finset.filter_map, Finset.card_map, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x _
  change ((rightInsertedPosition t b).succAbove x).val <
      ((rightBoundaryIndex t b).succAbove (Fin.cast (by omega) k)).val ↔ x.val < k.val
  cases b using Fin.cases with
  | zero => simp
  | succ b' =>
      cases b' using Fin.lastCases with
      | last => simp
      | cast b =>
          rw [rightInsertedPosition_interior, rightBoundaryIndex_interior]
          apply succAbove_val_lt_succAbove_iff_of_val_eq
          rfl

private theorem rightInsertedPosition_lt_succAbove_iff (t : Shuffle p q) (b : Fin (q + 2))
    (k : Fin (p + q + 1)) :
    (rightInsertedPosition t b).val <
        ((rightBoundaryIndex t b).succAbove (Fin.cast (by omega) k)).val ↔
      b ≤ (t.rightHom.toOrderHom k).castSucc := by
  cases b using Fin.cases with
  | zero => simp
  | succ b' =>
      cases b' using Fin.lastCases with
      | last =>
          simp only [Fin.succ_last, rightInsertedPosition_last, rightBoundaryIndex_last,
            Fin.succAbove_last, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_cast, Fin.val_last]
          omega
      | cast b =>
          rw [rightInsertedPosition_interior, rightBoundaryIndex_interior,
            val_lt_succAbove_iff_of_val_eq, Fin.le_iff_val_le_val]
          · simpa only [Fin.val_succ, Fin.val_cast, Fin.val_castSucc, Nat.succ_le_iff] using
              (rightIndex_lt_rightHom_iff t b k).symm
          · rfl

theorem rightHom_rightBoundaryShuffle_succAbove
    (t : Shuffle p q) (b : Fin (q + 2)) (k : Fin (p + q + 1)) :
    (rightBoundaryShuffle t b).rightHom.toOrderHom
        ((rightBoundaryIndex t b).succAbove (Fin.cast (by omega) k)) =
      b.succAbove (t.rightHom.toOrderHom k) := by
  apply Fin.ext
  rw [rightHom_val_eq_card_filter_rightPositions]
  rw [rightBoundaryShuffle, rightPositions_ofRightPositions,
    rightInsertedPositions, Set.powersetCard.val_map]
  unfold Set.powersetCard.insertSuccAbove
  rw [Set.powersetCard.val_ofCard, Finset.map_insert, Finset.filter_insert]
  simp only [Function.Embedding.coeFn_mk, finCongr_apply, Fin.val_cast,
    rightInsertedPosition_lt_succAbove_iff]
  have hcard := card_filter_map_rightInsertedPosition t b k t.rightPositions.val
  rw [← rightHom_val_eq_card_filter_rightPositions] at hcard
  split_ifs with hIns
  · rw [Finset.card_insert_of_notMem, hcard, Fin.succAbove_of_le_castSucc _ _ hIns, Fin.val_succ]
    simp
  · rw [hcard, Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge hIns), Fin.val_castSucc]

theorem leftHom_rightBoundaryShuffle_succAbove
    (t : Shuffle p q) (b : Fin (q + 2)) (k : Fin (p + q + 1)) :
    (rightBoundaryShuffle t b).leftHom.toOrderHom
        ((rightBoundaryIndex t b).succAbove (Fin.cast (by omega) k)) =
      t.leftHom.toOrderHom k := by
  apply Fin.ext
  rw [leftHom_val_eq_card_filter_leftPositions,
    leftHom_val_eq_card_filter_leftPositions,
    leftPositions_rightBoundaryShuffle]
  exact card_filter_map_rightInsertedPosition t b k t.leftPositions.val

end AlgebraicTopology.EilenbergZilber.Shuffle
