/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModIsBigOOfLeTwo
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for B-free divisor sums in arithmetic progressions for `h ≤ 2`

We specialize the estimate to the squarefree polynomials over the field of three elements in the
class of one modulo `X²` (`h = 1`), and to the squarefree two-fold divisor sum over the field of
two elements in the class of one modulo `X` (`h = 2`).
-/

open Polynomial Filter Asymptotics MetaMathlibExt

namespace MathlibExtTest.NumberTheory.BFreeDivisorSumModLeTwo

private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem squarefree_mod_X_sq :
    (fun N : ℕ => (bFreeDivisorSumMod (fun _ : (ZMod 3)[X] => 2) 1 N 1 (X ^ 2) : ℝ) -
        (3 : ℝ) ^ N / 6 *
          ∏' P : {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ X ^ 2},
            (1 - 1 / fqNorm P.val ^ 2))
      =O[atTop] fun N : ℕ => (3 : ℝ) ^ N / 6 *
        (∏' P : {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ X ^ 2},
          (1 - 1 / fqNorm P.val ^ 2)) / N := by
  have hm : (X : (ZMod 3)[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  have h := bFreeDivisorSumMod_isBigO_of_le_two (fun _ : (ZMod 3)[X] => 2)
    (fun _ _ _ => le_rfl) hm isCoprime_one_left (h := 1) le_rfl (by norm_num)
  have hnorm : fqNorm ((X : (ZMod 3)[X]) ^ 2) = 9 := by
    norm_num [fqNorm, hm, natDegree_pow, ZMod.card]
  have hfac (P : {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ X ^ 2}) :
      (1 - 1 / fqNorm P.val ^ 2 * ((Nat.choose (1 + 2 - 1) 2 : ℝ) +
        1 / fqNorm P.val * (1 - (Nat.choose (1 + 2 - 1) 2 : ℝ)))) =
        1 - 1 / fqNorm P.val ^ 2 := by
    norm_num
  simp only [hfac, hnorm, ZMod.card, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, mul_one, Nat.cast_ofNat] at h
  convert h using 3 <;> norm_num [div_div]

private theorem divisorCount_mod_X :
    (fun N : ℕ => (bFreeDivisorSumMod (fun _ : (ZMod 2)[X] => 2) 2 N 1 X : ℝ) -
        (2 : ℝ) ^ N * N / 2 *
          ∏' P : {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ X},
            (1 - 3 / fqNorm P.val ^ 2 + 2 / fqNorm P.val ^ 3))
      =O[atTop] fun N : ℕ => (2 : ℝ) ^ N * N / 2 *
        (∏' P : {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ X},
          (1 - 3 / fqNorm P.val ^ 2 + 2 / fqNorm P.val ^ 3)) / N := by
  have h := bFreeDivisorSumMod_isBigO_of_le_two (fun _ : (ZMod 2)[X] => 2)
    (fun _ _ _ => le_rfl) X_ne_zero isCoprime_one_left (h := 2) (by norm_num) le_rfl
  have hnorm : fqNorm (X : (ZMod 2)[X]) = 2 := by
    norm_num [fqNorm, X_ne_zero, ZMod.card]
  -- The only monic irreducible divisor of `X` is `X` itself.
  have hdiv : {P : (ZMod 2)[X] | P.Monic ∧ Irreducible P ∧ P ∣ X} = {X} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hPm, hP, hPX⟩
      exact eq_of_monic_of_associated hPm monic_X (hP.associated_of_dvd irreducible_X hPX)
    · rintro rfl
      exact ⟨monic_X, irreducible_X, dvd_rfl⟩
  have hfac (P : {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ X}) :
      (1 - 1 / fqNorm P.val ^ 2 * ((Nat.choose (2 + 2 - 1) 2 : ℝ) +
        1 / fqNorm P.val * (1 - (Nat.choose (2 + 2 - 1) 2 : ℝ)))) =
        1 - 3 / fqNorm P.val ^ 2 + 2 / fqNorm P.val ^ 3 := by
    norm_num [Nat.choose]
    ring
  simp only [hfac, hdiv, finprod_mem_singleton, hnorm, ZMod.card, show (2 : ℕ) - 1 = 1 from rfl,
    pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.cast_ofNat] at h
  convert h using 3 <;> ring

end MathlibExtTest.NumberTheory.BFreeDivisorSumModLeTwo
