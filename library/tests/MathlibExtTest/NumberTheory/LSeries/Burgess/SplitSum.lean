/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.SplitSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

open Finset
open scoped ComplexConjugate

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

-- One shift over a prime field, with a repeated factor.
example (χ : MulChar (ZMod 7) ℂ) (h : χ ≠ 1) :
    ‖∑ x : ZMod 7, χ (x * (x + 1) ^ 2)‖ ≤ Real.sqrt 7 := by
  simpa using χ.norm_sum_mul_prod_shifts_le h {()} (fun _ => 1) (by simp) (fun _ => 2)

-- Equal shifts are allowed: the bound is `#s * √q`, not the number of distinct roots.
example (χ : MulChar (ZMod 7) ℂ) (h : χ ≠ 1) :
    ‖∑ x : ZMod 7, χ (x * ((x + 2) ^ 3 * (x + 2)))‖ ≤ 2 * Real.sqrt 7 := by
  simpa [Fin.prod_univ_two] using χ.norm_sum_mul_prod_shifts_le h (univ : Finset (Fin 2))
    (fun _ => 2) (fun _ _ => by decide) ![3, 1]

-- With no shifts the bound is zero, so a nontrivial character sums to zero.
example {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h : χ ≠ 1) :
    ∑ x : F, χ x = 0 := by
  simpa using χ.norm_sum_mul_prod_shifts_le h (∅ : Finset Unit) (fun _ => 1) (by simp)
    (fun _ => 1)

-- The case of three shifts gives the four-shift correlation bound, since conjugating a
-- value of `χ` is the same as raising its argument to the power `orderOf χ - 1`.
example {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (hχ : χ ≠ 1) {a b c d : F}
    (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d) :
    ‖∑ x : F, χ (x + a) * χ (x + b) * conj (χ (x + c) * χ (x + d))‖ ≤
      3 * Real.sqrt (Fintype.card F) := by
  set r := orderOf χ
  have hr₀ : 0 < r := χ.orderOf_pos
  have hr₁ : r ≠ 1 := fun h => hχ (orderOf_eq_one_iff.mp h)
  have hconj (z : F) : conj (χ z) = χ (z ^ (r - 1)) := by
    have he : χ ^ (r - 1) = χ⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel hr₀, pow_orderOf_eq_one]
    rw [map_pow, ← χ.pow_apply' (by omega : r - 1 ≠ 0) z, he, ← χ.star_apply', Complex.star_def]
  have h := χ.norm_sum_mul_prod_shifts_le hχ (univ : Finset (Fin 3)) ![b - a, c - a, d - a]
    (by
      intro i _
      fin_cases i <;> simp [sub_eq_zero, Ne.symm hb, Ne.symm hc, Ne.symm hd])
    ![1, r - 1, r - 1]
  rw [card_univ, Fintype.card_fin] at h
  push_cast at h
  refine le_of_eq_of_le (congrArg norm (Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_)) h
  simp only [Equiv.coe_addRight, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pow_one, map_mul, hconj,
    add_add_sub_cancel]
  ring
