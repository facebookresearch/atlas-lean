/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.InversionMaximumCode

/-! # Total counts versus counts refined by left-to-right maxima -/

namespace MetaMathlibExt.InversionMaximumTest

private abbrev Word := (i : Fin 4) → Fin (i.val + 1)
private abbrev leftSet : Finset (Fin 3 → ℕ) :=
  {![0, 1, 1], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
private abbrev rightSet : Finset (Fin 3 → ℕ) :=
  {![0, 1, 1], ![0, 2, 1], ![1, 0, 2], ![1, 1, 0], ![2, 0, 1], ![2, 1, 0]}

private def avoiders (s : Finset (Fin 3 → ℕ)) : Finset Word :=
  Finset.univ.filter fun w ↦ ∀ i j k : Fin 4, i < j → j < k →
    ∀ p ∈ s, ¬ (∀ a b : Fin 3,
      (![(w i).val, (w j).val, (w k).val] a < ![(w i).val, (w j).val, (w k).val] b ↔ p a < p b))

private def records (w : Word) : ℕ :=
  (Finset.univ.filter fun i ↦ ∀ j < i, (w j).val < (w i).val).card

private lemma count_four (s : Finset (Fin 3 → ℕ)) : invSeqAvoidCount (s : Set _) 4 =
    (avoiders s).card := by
  rw [invSeqAvoidCount, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  have test (w : Word) : w ∈ avoiders s ↔
      ∀ p ∈ s, ¬ InvSeqContainsPattern (fun i ↦ (w i).val) p := by
    simp only [avoiders, Finset.mem_filter, Finset.mem_univ, true_and,
      invSeqContainsPattern_iff_exists_indices]
    unfold InvSeqPatternSameOrder; grind
  exact
    { toFun := fun w ↦ ⟨fun i ↦ ⟨w.val i, Nat.lt_succ_of_le (w.property.1 i)⟩,
        (test _).mpr w.property.2⟩
      invFun := fun w ↦ ⟨fun i ↦ (w.val i).val, fun i ↦ Nat.le_of_lt_succ (w.val i).isLt,
        (test _).mp w.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

-- All three classes have twelve words at length four. Among words with exactly two
-- left-to-right maxima, the first and third counts are seven and six, respectively.
example : invSeqAvoidCount (leftSet : Set _) 4 = 12 ∧ invSeqAvoidCount (rightSet : Set _) 4 = 12 ∧
    ((avoiders leftSet).filter (fun w ↦ records w = 2)).card = 7 ∧
      ((avoiders rightSet).filter (fun w ↦ records w = 2)).card = 6 := by
  have h : invSeqAvoidCount (leftSet : Set _) 4 = 12 := by rw [count_four]; decide +kernel
  have theorem14 := invSeq_wilf_102_110_six_class
  have transport := congrFun (theorem14.1.trans theorem14.2) 4
  simp only [leftSet, rightSet, Finset.coe_insert, Finset.coe_singleton] at h ⊢
  exact ⟨h, transport.symm.trans h, by decide +kernel, by decide +kernel⟩

end MetaMathlibExt.InversionMaximumTest
