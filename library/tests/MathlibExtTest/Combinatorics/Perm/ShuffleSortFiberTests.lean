/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Perm.ShuffleSortFibers
import MathlibExt.Combinatorics.Perm.EulerianLabelings
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# A shuffle fiber with both blocks nonempty

For `p=2`, `q=1` and the reversal `[2,1,0]`, the labeling `[1,1,0]` paired with the shuffle
`[0,2,1]` has sorting product equal to the reversal. Its two labeling fibers are `[1,0]`
and `[1]`. Both equivalences and their actual inverses are checked. Each full fiber has
two elements, because the singleton block may carry either binary label.
-/

noncomputable section

namespace ReversalShuffleFiberTests

open Equiv.Perm AlgebraicTopology.EilenbergZilber

private def reversal : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private def labels : Fin 3 → Fin 2 := ![1, 1, 0]

private def shuffle : Shuffle 2 1 where
  perm := Equiv.swap 1 2
  isShuffle := by constructor <;> decide

private def canonicalShuffle : Shuffle 2 1 where
  perm := Equiv.swap 0 1 * Equiv.swap 1 2
  isShuffle := by constructor <;> decide

private theorem sort_labels : Tuple.sort labels = reversal * shuffle.perm.symm := by
  apply Eq.symm
  apply Tuple.eq_sort_iff.mpr
  refine ⟨by decide, ?_⟩
  unfold IsStable
  decide

private theorem left_rank : blockRankLeft 2 1 reversal = Equiv.swap (0 : Fin 2) 1 := by
  unfold blockRankLeft
  have hs : Tuple.sort (fun i : Fin 2 => reversal (Fin.castAdd 1 i)) =
      Equiv.swap (0 : Fin 2) 1 := by
    apply Eq.symm
    apply Tuple.eq_sort_iff.mpr
    refine ⟨by decide, ?_⟩
    unfold IsStable
    decide
  rw [hs]
  decide

private theorem right_rank : blockRankRight 2 1 reversal = 1 := by
  apply Equiv.ext
  intro i
  exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private theorem canonical_shuffle :
    (sortedBlockShuffle 2 1 reversal).perm = canonicalShuffle.perm := by
  change reversal * blockPermutation 2 1 (blockRankLeft 2 1 reversal).symm
    (blockRankRight 2 1 reversal).symm = canonicalShuffle.perm
  rw [left_rank, right_rank]
  decide

private def leftLabels : {g : Fin 2 → Fin 2 // Tuple.sort g = blockRankLeft 2 1 reversal} :=
  ⟨![1, 0], by
    rw [left_rank]
    apply Eq.symm
    apply Tuple.eq_sort_iff.mpr
    refine ⟨by decide, ?_⟩
    unfold IsStable
    decide⟩

private def rightLabels : {g : Fin 1 → Fin 2 // Tuple.sort g = blockRankRight 2 1 reversal} :=
  ⟨![1], by
    rw [right_rank]
    apply Equiv.ext
    intro i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm⟩

private def input : ShuffleSortFiber 2 1 2 reversal := ⟨(labels, shuffle), by
  rw [sort_labels]
  change (reversal * shuffle.perm⁻¹) * shuffle.perm = reversal
  rw [mul_assoc, inv_mul_cancel, mul_one]⟩

example : splitShuffleLabelsEquiv 2 1 2 shuffle labels =
    (![1, 0], ![1]) := by
  change (fun i : Fin 2 => labels (shuffle.perm (Fin.castAdd 1 i)),
    fun i : Fin 1 => labels (shuffle.perm (Fin.natAdd 2 i))) = _
  decide

example : (shuffleSortFiberEquiv 2 1 2 reversal) input = (leftLabels, rightLabels) := by
  apply Prod.ext
  · apply Subtype.ext
    change (fun i => labels ((sortedBlockShuffle 2 1 reversal).perm (Fin.castAdd 1 i))) =
      ![1, 0]
    rw [canonical_shuffle]
    decide
  · apply Subtype.ext
    change (fun i => labels ((sortedBlockShuffle 2 1 reversal).perm (Fin.natAdd 2 i))) =
      ![1]
    rw [canonical_shuffle]
    decide

private theorem joined_labels :
    (splitShuffleLabelsEquiv 2 1 2 (sortedBlockShuffle 2 1 reversal)).symm
      (leftLabels.val, rightLabels.val) = labels := by
  change (fun i => Fin.addCases leftLabels.val rightLabels.val
    ((sortedBlockShuffle 2 1 reversal).perm.symm i)) = labels
  rw [canonical_shuffle]
  decide

example : (shuffleSortFiberEquiv 2 1 2 reversal).symm (leftLabels, rightLabels) = input := by
  apply Subtype.ext
  apply Prod.ext
  · change (splitShuffleLabelsEquiv 2 1 2 (sortedBlockShuffle 2 1 reversal)).symm
      (leftLabels.val, rightLabels.val) = labels
    exact joined_labels
  · apply Shuffle.ext
    change (Tuple.sort ((splitShuffleLabelsEquiv 2 1 2
      (sortedBlockShuffle 2 1 reversal)).symm (leftLabels.val, rightLabels.val))).symm *
        reversal = shuffle.perm
    rw [joined_labels, sort_labels]
    change (reversal * shuffle.perm⁻¹)⁻¹ * reversal = shuffle.perm
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

private def splitInput : SplitShuffleSortFiber 2 1 2 reversal :=
  ⟨(canonicalShuffle, leftLabels.val, rightLabels.val), by
    change canonicalShuffle.perm *
      blockPermutation 2 1 (Tuple.sort (![1, 0] : Fin 2 → Fin 2))
        (Tuple.sort (![1] : Fin 1 → Fin 2)) = reversal
    have hl : Tuple.sort (![1, 0] : Fin 2 → Fin 2) = blockRankLeft 2 1 reversal :=
      leftLabels.property
    have hr : Tuple.sort (![1] : Fin 1 → Fin 2) = blockRankRight 2 1 reversal :=
      rightLabels.property
    rw [hl, hr, left_rank, right_rank]
    decide⟩

example : (splitShuffleSortFiberEquiv 2 1 2 reversal) splitInput =
    (leftLabels, rightLabels) := by
  apply Prod.ext <;> apply Subtype.ext <;> rfl

example : (splitShuffleSortFiberEquiv 2 1 2 reversal).symm (leftLabels, rightLabels) =
    splitInput := by
  apply Subtype.ext
  apply Prod.ext
  · apply Shuffle.ext
    exact canonical_shuffle
  · rfl

example : Fintype.card (ShuffleSortFiber 2 1 2 reversal) = 2 ∧
    Fintype.card (SplitShuffleSortFiber 2 1 2 reversal) = 2 := by
  have hc : Fintype.card (ShuffleSortFiber 2 1 2 reversal) = 2 := by
    rw [Fintype.card_congr (shuffleSortFiberEquiv 2 1 2 reversal), Fintype.card_prod,
      card_sortFiber, card_sortFiber, left_rank, right_rank]
    decide
  refine ⟨hc, ?_⟩
  rw [← card_shuffleSortFiber_eq]
  exact hc

end ReversalShuffleFiberTests
