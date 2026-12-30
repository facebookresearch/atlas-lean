/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumIsBigOOfLeTwo
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for B-free divisor sums with one or two factors

The first example allows the exponent to be one on constants. The second tests the
squarefree case over the smallest field, with the binomial coefficient evaluated.
-/

open Polynomial Filter Asymptotics MetaMathlibExt

example {F : Type*} [Field F] [Fintype F] :
    (fun N : ℕ => (bFreeDivisorSum (fun f : F[X] => f.natDegree + 1) 1 N : ℝ) -
        (Fintype.card F : ℝ) ^ N / (1 - 1 / (Fintype.card F : ℝ)) *
          ∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
            (1 - 1 / fqNorm P.val ^ (P.val.natDegree + 1))) =O[atTop]
      fun N : ℕ => (Fintype.card F : ℝ) ^ N / (1 - 1 / (Fintype.card F : ℝ)) *
        (∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
          (1 - 1 / fqNorm P.val ^ (P.val.natDegree + 1))) / N := by
  simpa only [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, sub_self, mul_zero,
    add_zero, mul_one, Nat.sub_self, pow_zero] using
    bFreeDivisorSum_isBigO_of_le_two (fun f : F[X] => f.natDegree + 1)
      (fun _ _ hp => Nat.succ_le_succ hp.natDegree_pos) (h := 1) le_rfl (by decide)

private instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

example :
    (fun N : ℕ => (bFreeDivisorSum (fun _ : (ZMod 2)[X] => 2) 2 N : ℝ) -
        (2 : ℝ) ^ N * N / (1 - 1 / 2) *
          ∏' P : {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P},
            (1 - 1 / fqNorm P.val ^ 2 * (3 + 1 / fqNorm P.val * (-2)))) =O[atTop]
      fun N : ℕ => (2 : ℝ) ^ N * N / (1 - 1 / 2) *
        (∏' P : {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P},
          (1 - 1 / fqNorm P.val ^ 2 * (3 + 1 / fqNorm P.val * (-2)))) / N := by
  have h := bFreeDivisorSum_isBigO_of_le_two (fun _ : (ZMod 2)[X] => 2)
    (fun _ _ _ => le_rfl) (h := 2) (by decide) le_rfl
  norm_num [ZMod.card, show Nat.choose 3 2 = 3 by decide] at h ⊢
  exact h

-- The monic weight at s = 2 is the reciprocal of the squared norm.
example {F : Type*} [Field F] [Fintype F] :
    Summable fun f : {f : F[X] // f.Monic} => 1 / fqNorm f.val ^ 2 := by
  refine (summable_monic_weight (F := F) (s := 2) (by norm_num)).congr fun f => ?_
  simp only [fqNorm, ite_eq_right f.property.ne_zero, neg_mul,
    Real.rpow_neg (by positivity : 0 ≤ (Fintype.card F : ℝ)), one_div, ← pow_mul]
  rw [mul_comm (2 : ℝ), ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast]
