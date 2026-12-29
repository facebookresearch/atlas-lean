/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleBoundaryLeft.Positions

@[expose] public section

namespace AlgebraicTopology.EilenbergZilber.Shuffle

variable {p q : ℕ}
private theorem leftIndex_lt_leftHom_iff (t : Shuffle p q) (a : Fin p)
    (k : Fin (p + q + 1)) :
    a.val < (t.leftHom.toOrderHom k).val ↔
      (t.perm (Fin.castAdd q a)).val < k.val := by
  rw [leftHom_val_eq_card_filter_leftPositions]
  rw [leftPositions, Set.powersetCard.val_ofFinEmb]
  rw [Finset.filter_map, Finset.card_map]
  apply Fin.lt_card_filter_univ_iff_apply_of_imp
  intro i j hji hi
  change (t.perm (Fin.castAdd q i)).val < k.val at hi
  change (t.perm (Fin.castAdd q j)).val < k.val
  have hle := Fin.le_iff_val_le_val.mp (t.isShuffle.1.monotone hji)
  omega

theorem rightPositions_leftBoundaryShuffle (t : Shuffle p q)
    (a : Fin (p + 2)) :
    (leftBoundaryShuffle t a).rightPositions.val =
      Finset.map (finCongr (by omega)).toEmbedding
        (Finset.map (leftInsertedPosition t a).succAboveEmb
          t.rightPositions.val) := by
  classical
  let e : Fin (p + q + 1) ≃ Fin ((p + 1) + q) := finCongr (by omega)
  ext x
  change (x ∈ (leftBoundaryShuffle t a).rightPositions) ↔ _
  rw [mem_rightPositions_iff_not_mem_leftPositions]
  rw [leftBoundaryShuffle, leftPositions_ofLeftPositions,
    mem_leftInsertedPositions_iff]
  change ¬(e (leftInsertedPosition t a) = x ∨
      ∃ k ∈ t.leftPositions,
        e ((leftInsertedPosition t a).succAbove k) = x) ↔ _
  simp only [Finset.mem_map]
  constructor
  · intro hx
    let x' : Fin (p + q + 1) := e.symm x
    have hxne : x' ≠ leftInsertedPosition t a := by
      intro h
      apply hx
      left
      rw [← h]
      exact e.apply_symm_apply x
    have hxrange : x' ∈ Set.range (leftInsertedPosition t a).succAbove := by
      rw [Fin.range_succAbove]
      simpa using hxne
    obtain ⟨y, hy⟩ := hxrange
    have hyNotLeft : y ∉ t.leftPositions := by
      intro hyLeft
      apply hx
      right
      refine ⟨y, hyLeft, ?_⟩
      rw [hy]
      exact e.apply_symm_apply x
    have hyRight : y ∈ t.rightPositions :=
      (mem_rightPositions_iff_not_mem_leftPositions t y).mpr hyNotLeft
    refine ⟨(leftInsertedPosition t a).succAbove y, ?_, ?_⟩
    · exact ⟨y, hyRight, rfl⟩
    · rw [hy]
      exact e.apply_symm_apply x
  · rintro ⟨z, ⟨y, hyRight, rfl⟩, rfl⟩
    rintro (hInserted | ⟨k, hkLeft, hk⟩)
    · exact (leftInsertedPosition t a).succAbove_ne y
        (e.injective hInserted).symm
    · have hsucc : (leftInsertedPosition t a).succAbove k =
          (leftInsertedPosition t a).succAbove y := e.injective hk
      have hky : k = y := Fin.succAbove_right_injective hsucc
      subst k
      exact (mem_rightPositions_iff_not_mem_leftPositions t y).mp hyRight hkLeft

private theorem card_filter_map_leftInsertedPosition (t : Shuffle p q)
    (a : Fin (p + 2)) (k : Fin (p + q + 1)) (s : Finset (Fin (p + q))) :
    ((Finset.map leftBoundaryFinEquiv.toEmbedding
        (Finset.map (leftInsertedPosition t a).succAboveEmb s)).filter fun x =>
      x.val < ((leftBoundaryIndex t a).succAbove (Fin.cast (by omega) k)).val).card =
      (s.filter fun x => x.val < k.val).card := by
  rw [Finset.filter_map, Finset.card_map, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x _
  change ((leftInsertedPosition t a).succAbove x).val <
      ((leftBoundaryIndex t a).succAbove (Fin.cast (by omega) k)).val ↔ x.val < k.val
  cases a using Fin.cases with
  | zero => simp
  | succ a' =>
      cases a' using Fin.lastCases with
      | last => simp
      | cast a =>
          rw [leftInsertedPosition_interior, leftBoundaryIndex_interior]
          apply succAbove_val_lt_succAbove_iff_of_val_eq
          rfl

private theorem leftInsertedPosition_lt_succAbove_iff (t : Shuffle p q)
    (a : Fin (p + 2)) (k : Fin (p + q + 1)) :
    (leftInsertedPosition t a).val <
        ((leftBoundaryIndex t a).succAbove (Fin.cast (by omega) k)).val ↔
      a ≤ (t.leftHom.toOrderHom k).castSucc := by
  cases a using Fin.cases with
  | zero => simp
  | succ a' =>
      cases a' using Fin.lastCases with
      | last =>
          simp only [Fin.succ_last, leftInsertedPosition_last, leftBoundaryIndex_last,
            Fin.succAbove_last, Fin.le_iff_val_le_val, Fin.val_last, Fin.val_castSucc, Fin.val_cast]
          omega
      | cast a =>
          rw [leftInsertedPosition_interior, leftBoundaryIndex_interior]
          refine (val_lt_succAbove_iff_of_val_eq _ _ ?_ _).trans ?_
          · rfl
          · exact (leftIndex_lt_leftHom_iff t a k).symm

theorem leftHom_leftBoundaryShuffle_succAbove
    (t : Shuffle p q) (a : Fin (p + 2)) (k : Fin (p + q + 1)) :
    (leftBoundaryShuffle t a).leftHom.toOrderHom
        ((leftBoundaryIndex t a).succAbove (Fin.cast (by omega) k)) =
      a.succAbove (t.leftHom.toOrderHom k) := by
  apply Fin.ext
  rw [leftHom_val_eq_card_filter_leftPositions, leftBoundaryShuffle, leftPositions_ofLeftPositions,
    leftInsertedPositions, Set.powersetCard.val_map]
  unfold Set.powersetCard.insertSuccAbove
  rw [Set.powersetCard.val_ofCard, Finset.map_insert, Finset.filter_insert]
  have hcard := card_filter_map_leftInsertedPosition t a k t.leftPositions.val
  have hiff := leftInsertedPosition_lt_succAbove_iff t a k
  split_ifs with hIns
  · rw [Finset.card_insert_of_notMem, Fin.succAbove_of_le_castSucc _ _ (hiff.mp hIns),
      Fin.val_succ, leftHom_val_eq_card_filter_leftPositions]
    · exact congrArg Nat.succ hcard
    · simp
  · rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge (hiff.not.mp hIns)),
      Fin.val_castSucc, leftHom_val_eq_card_filter_leftPositions]
    exact hcard

theorem rightHom_leftBoundaryShuffle_succAbove
    (t : Shuffle p q) (a : Fin (p + 2)) (k : Fin (p + q + 1)) :
    (leftBoundaryShuffle t a).rightHom.toOrderHom
        ((leftBoundaryIndex t a).succAbove (Fin.cast (by omega) k)) =
      t.rightHom.toOrderHom k := by
  apply Fin.ext
  rw [rightHom_val_eq_card_filter_rightPositions,
    rightHom_val_eq_card_filter_rightPositions,
    rightPositions_leftBoundaryShuffle]
  exact card_filter_map_leftInsertedPosition t a k t.rightPositions.val

end AlgebraicTopology.EilenbergZilber.Shuffle
