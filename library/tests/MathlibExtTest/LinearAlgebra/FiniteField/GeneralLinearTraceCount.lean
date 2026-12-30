/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.GeneralLinearTraceCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix.GeneralLinearGroup

private abbrev F (n q : ℕ) (t : ZMod q) :=
  {A : GeneralLinearGroup (Fin n) (ZMod q) // (A : Matrix (Fin n) (Fin n) (ZMod q)).trace = t}

private theorem field_card (q : ℕ) [NeZero q] : Nat.card (ZMod q) = q := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

-- The sign reverses in odd dimension: |GL₃(𝔽₂)| = 168, but fewer matrices have trace zero.
example : Nat.card (F 3 2 0) = 80 := by
  have h := card_mul_natCard_trace_eq (ZMod 2) 3 0
  have hG : (∏ i : Fin 3, (2 ^ 3 - 2 ^ i.val : ℕ)) = 168 := by decide
  rw [field_card, ite_eq_left rfl, hG] at h
  change (2 : ℤ) * Nat.card (F 3 2 0) = 160 at h
  omega

-- In GL₂(𝔽₃), the zero fiber has size 18 and both nonzero fibers have size 15.
example : Nat.card (F 2 3 0) = 18 ∧ Nat.card (F 2 3 1) = 15 ∧ Nat.card (F 2 3 2) = 15 := by
  have h := card_mul_natCard_trace_eq (ZMod 3) 2 0
  have hd := natCard_trace_zero_sub_of_ne_zero (ZMod 3) 2 1 one_ne_zero
  have he := natCard_trace_eq_of_ne_zero (ZMod 3) 2 1 2 one_ne_zero (by decide)
  have hG : (∏ i : Fin 2, (3 ^ 2 - 3 ^ i.val : ℕ)) = 48 := by decide
  rw [field_card, ite_eq_left rfl, hG] at h
  rw [field_card] at hd
  change Nat.card (F 2 3 1) = Nat.card (F 2 3 2) at he
  change (Nat.card (F 2 3 0) : ℤ) - Nat.card (F 2 3 1) = 3 at hd
  change (3 : ℤ) * Nat.card (F 2 3 0) = 54 at h
  omega

-- In dimension zero the unique empty matrix has trace zero.
example : Nat.card (F 0 2 0) = 1 ∧ Nat.card (F 0 2 1) = 0 := by
  have h := card_mul_natCard_trace_eq (ZMod 2) 0 0
  have hd := natCard_trace_zero_sub_of_ne_zero (ZMod 2) 0 1 one_ne_zero
  rw [field_card, ite_eq_left rfl, Finset.prod_of_isEmpty] at h
  rw [field_card] at hd
  change (2 : ℤ) * Nat.card (F 0 2 0) = 2 at h
  change (Nat.card (F 0 2 0) : ℤ) - Nat.card (F 0 2 1) = 1 at hd
  omega

-- Independently count all 16 binary two-by-two matrices using their four entries.
private def binaryCount (t : ZMod 2) : ℕ :=
  (Finset.univ.filter fun x : Fin 4 → ZMod 2 =>
    x 0 * x 3 - x 1 * x 2 ≠ 0 ∧ x 0 + x 3 = t).card

example : binaryCount 0 = 4 ∧ binaryCount 1 = 2 := by decide

end Matrix.GeneralLinearGroup
