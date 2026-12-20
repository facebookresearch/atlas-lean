/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B010b0

/-!
# Tests for the three signed inversion sequence Wilf-equivalences

Independent enumeration at length three and concrete pattern witnesses exercise all three cases.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 5.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B010b0

open MetaMathlibExt

private abbrev first (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, b⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩}

private abbrev second (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, b⟩, ⟨.eq, false, true⟩}

private abbrev third (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, b⟩, ⟨.lt, true, false⟩, ⟨.gt, false, true⟩}

private instance {n : ℕ} (e : Fin n → ℕ × Bool) (p : SignedPattern2) :
    Decidable (SignedInvSeqContains e p) := by
  unfold SignedInvSeqContains
  infer_instance

private def word (a : (i : Fin 3) → Fin (i.val + 1) × Bool) (i : Fin 3) : ℕ × Bool :=
  ((a i).1.val, (a i).2)

private abbrev BoundedAvoiders (B : Finset SignedPattern2) :=
  {a : (i : Fin 3) → Fin (i.val + 1) × Bool // ∀ p ∈ B, ¬ SignedInvSeqContains (word a) p}

private theorem enumerated_count (B : Finset SignedPattern2) (k : ℕ)
    (h : Fintype.card (BoundedAvoiders B) = k) : signedInvAvoidCount B 3 = k := by
  let equiv : {e : Fin 3 → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
      ∀ p ∈ B, ¬ SignedInvSeqContains e p} ≃ BoundedAvoiders B := {
    toFun := fun e => ⟨fun i => (⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩,
      (e.val i).2), e.property.2⟩
    invFun := fun a => ⟨word a.val, fun i => Nat.le_of_lt_succ (a.val i).1.isLt, a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [signedInvAvoidCount, Nat.card_congr equiv, Nat.card_eq_fintype_card]
  exact h

example : signedInvAvoidCount (first true) 3 = 17 := enumerated_count _ _ (by decide)

example : signedInvAvoidCount (first false) 3 = 17 := by
  rw [← congrFun signedInvSeq_wilf_b1b0_b0b0_b01_0b0.1 3]
  exact enumerated_count _ _ (by decide)

example : signedInvAvoidCount (second true) 3 = 17 := enumerated_count _ _ (by decide)

example : signedInvAvoidCount (second false) 3 = 17 := by
  rw [← congrFun signedInvSeq_wilf_b1b0_b0b0_b01_0b0.2.1 3]
  exact enumerated_count _ _ (by decide)

example : signedInvAvoidCount (third true) 3 = 22 := enumerated_count _ _ (by decide)

example : signedInvAvoidCount (third false) 3 = 22 := by
  rw [← congrFun signedInvSeq_wilf_b1b0_b0b0_b01_0b0.2.2 3]
  exact enumerated_count _ _ (by decide)

example (b : Bool) :
    let e : Fin 3 → ℕ × Bool := fun i => if i = 0 then (0, false) else (1, i == 1 || b)
    (∀ i, (e i).1 ≤ i) ∧ SignedInvSeqContains e ⟨.eq, true, b⟩ ∧
      (∀ p ∈ first (!b), ¬ SignedInvSeqContains e p) ∧
      (∀ p ∈ second (!b), ¬ SignedInvSeqContains e p) ∧
      (∀ p ∈ third (!b), ¬ SignedInvSeqContains e p) := by
  cases b <;> unfold SignedInvSeqContains <;> decide

end MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B010b0
