/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.NormShiftListFamily

open Polynomial Polynomial.NormShiftList

-- A proper ternary list at all nine field elements: degree at most four, 81 answers.
example : let E := GaloisField 3 2
    ∃ (A : Finset E) (C : Finset (E → E)), A.card = 3 ∧ C.card = 81 ∧ ∀ w ∈ C,
      (∃ f : E[X], f.natDegree ≤ 4 ∧ ∀ x, w x = f.eval x) ∧ ∀ x, w x ∈ A := by
  classical
  intro E
  let : Fintype E := Fintype.ofFinite E
  have hE : Fintype.card E = 3 ^ 2 :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 3 2 (by decide))
  obtain ⟨A, C, _, ha, hc, hw⟩ := exists_zero_error_words (ZMod 3) E 2
    (by rw [ZMod.card]; exact hE)
  norm_num [ZMod.card] at ha hc hw
  exact ⟨A, C, ha, hc, hw⟩

-- Nonprime base size: shifted norms from the field of 16 to its subfield of size four.
example : let F := GaloisField 2 2
    let E := FiniteField.Extension F 2 2
    letI : Fintype E := Fintype.ofFinite E
    Matrix.rank (R := E) (fun x y : E ↦ algebraMap F E (Algebra.norm F (x + y))) = 4 := by
  classical
  intro F E
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  exact norm_rank F E 2 (by
    simpa only [← Nat.card_eq_fintype_card] using FiniteField.natCard_extension F 2 2)

-- For r=2, k=n-1. The family contains as many distinct evaluation words as there are
-- binary-valued functions on the evaluation field; the degree cap allows the full RS code.
example : let E := GaloisField 2 3
    ∃ L : Finset E[X], L.card = Nat.card (E → ZMod 2) ∧
      ∀ f ∈ L, f.natDegree ≤ 7 ∧ ∀ x, f.eval x ∈ Set.range (algebraMap (ZMod 2) E) := by
  classical
  intro E
  let : Fintype E := Fintype.ofFinite E
  have hc : Fintype.card E = 2 ^ 3 :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 3 (by decide))
  obtain ⟨L, hl, hv, _⟩ := exists_norm_shift_family (ZMod 2) E 3 (by rw [ZMod.card]; exact hc)
  norm_num [ZMod.card] at hv
  refine ⟨L, ?_, hv⟩
  rw [hl, Nat.card_eq_fintype_card, Fintype.card_fun, hc, ZMod.card]
