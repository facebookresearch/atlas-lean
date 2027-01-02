/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf201210
import all MathlibExt.Combinatorics.Enumerative.InversionSixPatternRecordBlocks

/-! # Checking record-block repetition and the common length-four count -/

open MetaMathlibExt MetaMathlibExt.SixPatternBlocks

-- In the final block 4 is a record, 3 and 2 are the smaller letters, and the bit is set.
-- The final family repeats the minimum 2, not the record 4.
example :
    let ds : List Block := [⟨0, [], true⟩, ⟨1, [], true⟩, ⟨4, [3, 2], true⟩]
    Valid 0 0 ds ∧
      render .earlyDown ds = [0, 0, 1, 1, 4, 4, 3, 2] ∧
      render .earlyUp ds = [0, 0, 1, 1, 4, 4, 2, 3] ∧
      render .lateDown ds = [0, 0, 1, 1, 4, 3, 2, 4] ∧
      render .lateUp ds = [0, 0, 1, 1, 4, 2, 3, 4] ∧
      render .bottom ds = [0, 0, 1, 1, 4, 3, 2, 2] := by
  simp [Valid, width, Bool.toNat, render, word, tail, up, late, opt, orient]

private abbrev E := (i : Fin 4) → Fin (i.val + 1)
private def acceptable (f : E) := ∀ i j k, i < j → j < k →
  Rel .earlyDown (f i).val (f j).val (f k).val

private instance (f : E) : Decidable (acceptable f) := by
  unfold acceptable Rel up late; infer_instance

private lemma triples {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).Triplewise (Rel .earlyDown) ↔
      ∀ i j k, i < j → j < k → Rel .earlyDown (f i) (f j) (f k) := by
  rw [List.triplewise_iff_getElem]
  constructor
  · intro h i j k ij jk; simpa using h i.val j.val k.val ij jk (by simp)
  · intro h i j k ij jk hk
    have kn : k < n := by simpa using hk
    simpa using h ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, kn⟩ ij jk

-- Enumerate the 24 possible inversion sequences, then use the theorem to transfer the count
-- rather than independently enumerating the other endpoint.
example : invSeqAvoidCount (patterns .bottom) 4 = 10 := by
  have eqn := invSeq_wilf_000_010_120_six_class
  refine (congrFun (eqn.1.trans (eqn.2.1.trans (eqn.2.2.1.trans eqn.2.2.2))) 4).symm.trans ?_
  let A := {e : Fin 4 → ℕ // (∀ i, e i ≤ i) ∧
    ∀ p ∈ patterns .earlyDown, ¬ InvSeqContainsPattern e p}
  have spec (f : E) : acceptable f ↔ ∀ p ∈ patterns .earlyDown,
      ¬ InvSeqContainsPattern (fun i => (f i).val) p := by
    rw [← triplewise_ofFn_iff_forall_not_invSeqContainsPattern (R := Rel .earlyDown)
      (S := patterns .earlyDown) (rel_iff .earlyDown), triples]; rfl
  let equiv : A ≃ {f : E // acceptable f} := {
    toFun := fun e => ⟨fun i => ⟨e.val i, Nat.lt_succ_of_le (e.2.1 i)⟩, (spec _).mpr e.2.2⟩
    invFun := fun f => ⟨fun i => (f.val i).val, fun i => Nat.le_of_lt_succ (f.val i).isLt,
      (spec _).mp f.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  change Nat.card A = 10
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card]; decide
