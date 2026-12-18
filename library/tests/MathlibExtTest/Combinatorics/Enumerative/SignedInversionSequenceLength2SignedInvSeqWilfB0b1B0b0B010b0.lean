/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB0b1B0b0B010b0

/-!
# Tests for the Wilf-equivalence of Theorem 4

The two four-pattern sets differ only in the equal-letter pattern on barred entries. The
distinguishing words contain that pattern on one side while avoiding the other side, a word
containing a common pattern is ruled out on both sides, and both sides count 4 avoiders at
length two and 12 at length three.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB0b1B0b0B010b0

open MetaMathlibExt

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, true, b⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩}

-- Two barred zeroes contain the equal-letter pattern and avoid the other side.
example (b : Bool) :
    let e := fun i : Fin 2 => (0, i == 0 || b)
    SignedInvSeqContains e ⟨.eq, true, b⟩ ∧ ∀ p ∈ patterns (!b), ¬ SignedInvSeqContains e p := by
  cases b <;> unfold SignedInvSeqContains <;> decide

-- A barred rise is a common pattern, so this word is ruled out on both sides.
example (b : Bool) :
    let e : Fin 2 → ℕ × Bool := ![(0, true), (1, true)]
    ∃ p ∈ patterns b, SignedInvSeqContains e p := by
  refine ⟨⟨.lt, true, true⟩, by simp [patterns], 0, 1, ?_⟩
  decide

-- Enumerate the 8 signed inversion sequences at length two and transfer the count.
example : signedInvAvoidCount (patterns true) 2 = 4 ∧
    signedInvAvoidCount (patterns false) 2 = 4 := by
  rw [← congrFun signedInvSeq_wilf_b0b1_b0b0_b01_0b0 2, and_self]
  let word (a : (i : Fin 2) → Fin (i.val + 1) × Bool) (i : Fin 2) : ℕ × Bool :=
    ((a i).1.val, (a i).2)
  let good (a) := ∀ p ∈ patterns true, ¬ SignedInvSeqContains (word a) p
  let equiv : {e : Fin 2 → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
      ∀ p ∈ patterns true, ¬ SignedInvSeqContains e p} ≃ {a // good a} := {
    toFun := fun ⟨e, bound, avoids⟩ =>
      ⟨fun i => (⟨(e i).1, Nat.lt_succ_of_le (bound i)⟩, (e i).2), avoids⟩
    invFun := fun a => ⟨word a.val, fun i => Nat.le_of_lt_succ (a.val i).1.isLt, a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let : DecidablePred good := fun a => by
    unfold good SignedInvSeqContains
    infer_instance
  rw [signedInvAvoidCount, Nat.card_congr equiv, Nat.card_eq_fintype_card]
  decide

-- Enumerate the 48 signed inversion sequences at length three and transfer the count.
example : signedInvAvoidCount (patterns true) 3 = 12 ∧
    signedInvAvoidCount (patterns false) 3 = 12 := by
  rw [← congrFun signedInvSeq_wilf_b0b1_b0b0_b01_0b0 3, and_self]
  let word (a : (i : Fin 3) → Fin (i.val + 1) × Bool) (i : Fin 3) : ℕ × Bool :=
    ((a i).1.val, (a i).2)
  let good (a) := ∀ p ∈ patterns true, ¬ SignedInvSeqContains (word a) p
  let equiv : {e : Fin 3 → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
      ∀ p ∈ patterns true, ¬ SignedInvSeqContains e p} ≃ {a // good a} := {
    toFun := fun ⟨e, bound, avoids⟩ =>
      ⟨fun i => (⟨(e i).1, Nat.lt_succ_of_le (bound i)⟩, (e i).2), avoids⟩
    invFun := fun a => ⟨word a.val, fun i => Nat.le_of_lt_succ (a.val i).1.isLt, a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let : DecidablePred good := fun a => by
    unfold good SignedInvSeqContains
    infer_instance
  rw [signedInvAvoidCount, Nat.card_congr equiv, Nat.card_eq_fintype_card]
  decide

end MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB0b1B0b0B010b0
