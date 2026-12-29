/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.InversionRepeatedMaximum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Triplewise

/-! # Checking both Wilf-equivalences against finite inversion tables -/

open MetaMathlibExt MetaMathlibExt.RepeatedMaximum

-- Enumerate only the bounded entries. The test counts all triples directly, independently
-- of the change to the repeated maxima used to prove the general theorem.
private abbrev Table (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

private def valid (s : Bool) {n : ℕ} (f : Table n) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → OK s true (f i).val (f j).val (f k).val

private instance {s : Bool} {n : ℕ} (f : Table n) : Decidable (valid s f) := by
  cases s <;> unfold valid OK Lower <;> infer_instance

private lemma by_table (s : Bool) (n : ℕ) : invSeqAvoidCount (pats s true) n =
    (Finset.univ.filter (valid s : Table n → Prop)).card := by
  rw [invSeqAvoidCount, ← Nat.card_eq_finsetCard]
  have ok (f : Fin n → ℕ) :
      (∀ b ∈ pats s true, ¬ InvSeqContainsPattern f b) ↔
        ∀ i j k : Fin n, i < j → j < k → OK s true (f i) (f j) (f k) := by
    constructor
    · intro h i j k hij hjk
      exact (ok_iff ..).mpr fun b hb ht ↦ h b hb
        ((invSeqContainsPattern_iff_exists_indices ..).mpr ⟨i, j, k, hij, hjk, ht⟩)
    · intro h b hb hc
      obtain ⟨i, j, k, hij, hjk, ht⟩ := (invSeqContainsPattern_iff_exists_indices ..).mp hc
      exact (ok_iff ..).mp (h i j k hij hjk) b hb ht
  apply Nat.card_congr
  exact {
    toFun := fun f ↦ ⟨fun i ↦ ⟨f.val i, Nat.lt_succ_of_le (f.property.1 i)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ok _).mp f.property.2⟩⟩
    invFun := fun f ↦ ⟨fun i ↦ (f.val i).val, fun i ↦ Nat.le_of_lt_succ (f.val i).isLt,
      (ok _).mpr (Finset.mem_filter.mp f.property).2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

-- At length five the two families have different totals; in each family changing 101
-- to 110 preserves its own count, not merely the sum of the two counts.
example : invSeqAvoidCount (pats true false) 5 = 62 ∧
    invSeqAvoidCount (pats false false) 5 = 67 := by
  have b : invSeqAvoidCount (pats true true) = invSeqAvoidCount (pats true false) :=
    invSeq_wilf_102_120_101_110_parts_B_C.1
  have c : invSeqAvoidCount (pats false true) = invSeqAvoidCount (pats false false) := by
    convert invSeq_wilf_102_120_101_110_parts_B_C.2 using 2 <;>
      ext q <;> simp only [pats, Bool.false_eq_true, ite_false, ite_true, Set.mem_insert_iff,
        Set.mem_singleton_iff] <;> tauto
  rw [← b, ← c, by_table, by_table]
  decide
