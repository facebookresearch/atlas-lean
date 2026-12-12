/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b0B0001
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for signed inversion sequences in class C39

Enumerating length-three avoiders verifies both counts. The generating-function identity
at the normalized Catalan square root gives a denominator-cleared Catalan decomposition.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C39).
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b0B0001

open MetaMathlibExt PowerSeries

private abbrev B : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, false⟩}

private abbrev C : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩, ⟨.lt, false, false⟩}

example : signedInvAvoidCount B 3 = 13 ∧ signedInvAvoidCount C 3 = 13 := by
  constructor
  · let word (a : (i : Fin 3) → Fin (i.val + 1) × Bool) (i : Fin 3) : ℕ × Bool :=
      ((a i).1.val, (a i).2)
    let good a := ∀ p ∈ B, ¬ SignedInvSeqContains (word a) p
    let equiv : {e : Fin 3 → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
        ∀ p ∈ B, ¬ SignedInvSeqContains e p} ≃ {a // good a} := {
      toFun := fun ⟨e, bound, avoids⟩ =>
        ⟨fun i => (⟨(e i).1, Nat.lt_succ_of_le (bound i)⟩, (e i).2), avoids⟩
      invFun := fun a => ⟨word a.val, fun i => Nat.le_of_lt_succ (a.val i).1.isLt, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let : DecidablePred good := fun a => by
      unfold good SignedInvSeqContains
      infer_instance
    rw [signedInvAvoidCount_eq_card, Nat.card_congr equiv, Nat.card_eq_fintype_card]
    decide
  · let word (a : (i : Fin 3) → Fin (i.val + 1) × Bool) (i : Fin 3) : ℕ × Bool :=
      ((a i).1.val, (a i).2)
    let good a := ∀ p ∈ C, ¬ SignedInvSeqContains (word a) p
    let equiv : {e : Fin 3 → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
        ∀ p ∈ C, ¬ SignedInvSeqContains e p} ≃ {a // good a} := {
      toFun := fun ⟨e, bound, avoids⟩ =>
        ⟨fun i => (⟨(e i).1, Nat.lt_succ_of_le (bound i)⟩, (e i).2), avoids⟩
      invFun := fun a => ⟨word a.val, fun i => Nat.le_of_lt_succ (a.val i).1.isLt, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let : DecidablePred good := fun a => by
      unfold good SignedInvSeqContains
      infer_instance
    rw [signedInvAvoidCount_eq_card, Nat.card_congr equiv, Nat.card_eq_fintype_card]
    decide

private abbrev K : ℚ⟦X⟧ := map (Nat.castRingHom ℚ) catalanSeries

example : (1 - X) ^ 2 * (1 - 2 * X) * signedInvAvoidGF B =
    (1 - X) * (1 - 2 * X) * K + X ^ 2 := by
  have hk : K ^ 2 * X + 1 = K := by
    simpa only [map_pow, map_add, map_mul, map_X, map_one] using
      congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  have hs : (1 - 2 * X * K) ^ 2 = (1 - 4 * X : ℚ⟦X⟧) := by
    linear_combination 4 * X * hk
  have hf := signedInvSeq_wilf_and_gf_b1b0_b0b0_b00_01.2 (1 - 2 * X * K) (by simp) hs
  have h2 : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num [map_ofNat] at hc
  apply mul_left_cancel₀ (show (2 * X : ℚ⟦X⟧) ≠ 0 from
    mul_ne_zero h2 X_ne_zero)
  calc
    _ = 1 - 3 * X + 2 * X ^ 2 + 2 * X ^ 3 -
        (1 - 3 * X + 2 * X ^ 2) * (1 - 2 * X * K) := by
      simpa only [mul_assoc] using hf
    _ = (2 * X) * ((1 - X) * (1 - 2 * X) * K + X ^ 2) := by ring

end SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b0B0001

end MathlibExtTest.Combinatorics.Enumerative
