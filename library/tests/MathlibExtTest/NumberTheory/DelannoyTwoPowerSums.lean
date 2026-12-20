/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DelannoyHarmonicCongruence
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.DelannoyTriangleWanted

private theorem coprime_two_five : IsCoprime (2 : ℤ) 5 :=
  ⟨-2, 1, by decide⟩

private theorem coprime_two_seven : IsCoprime (2 : ℤ) 7 :=
  ⟨-3, 1, by decide⟩

-- At the smallest allowed prime p = 5, the four terms are 2, 2, 11, 4 modulo 25
-- and 2, 1, 2, 1 modulo 5. The Fermat quotient is (16 - 1) / 5 = 3.
example : (∑ k ∈ Finset.Icc (1 : ℕ) 4, (2 : ZMod 25) ^ k * (k : ZMod 25)⁻¹) = 19 := by
  rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
  norm_num [Finset.sum_insert]
  rw [
    (ZMod.inv_eq_of_mul_eq_one 25 2 13 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 25 3 17 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 25 4 19 (by decide))]
  decide

example : (∑ k ∈ Finset.Icc (1 : ℕ) 4, (2 : ZMod 5) ^ k * ((k : ZMod 5) ^ 2)⁻¹) = 1 := by
  rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
  norm_num [Finset.sum_insert]
  rw [
    (ZMod.inv_eq_of_mul_eq_one 5 4 4 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 5 9 4 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 5 16 1 (by decide))]
  decide

example :
    -2 * (Int.fermatQuotient 5 (by decide) 2 coprime_two_five : ZMod 25) = 19 ∧
      -((Int.fermatQuotient 5 (by decide) 2 coprime_two_five : ZMod 5)) ^ 2 = 1 := by
  rw [Int.fermatQuotient_eq]
  decide

-- With six terms at p = 7, the sums are 31 modulo 49 and 3 modulo 7, with q = 9.
example : (∑ k ∈ Finset.Icc (1 : ℕ) 6, (2 : ZMod 49) ^ k * (k : ZMod 49)⁻¹) = 31 := by
  rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]
  norm_num [Finset.sum_insert]
  rw [
    (ZMod.inv_eq_of_mul_eq_one 49 2 25 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 49 3 33 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 49 4 37 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 49 5 10 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 49 6 41 (by decide))]
  decide

example : (∑ k ∈ Finset.Icc (1 : ℕ) 6, (2 : ZMod 7) ^ k * ((k : ZMod 7) ^ 2)⁻¹) = 3 := by
  rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]
  norm_num [Finset.sum_insert]
  rw [
    (ZMod.inv_eq_of_mul_eq_one 7 4 2 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 7 9 4 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 7 16 4 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 7 25 2 (by decide)),
    (ZMod.inv_eq_of_mul_eq_one 7 36 1 (by decide))]
  decide

example :
    -2 * (Int.fermatQuotient 7 (by decide) 2 coprime_two_seven : ZMod 49) = 31 ∧
      -((Int.fermatQuotient 7 (by decide) 2 coprime_two_seven : ZMod 7)) ^ 2 = 3 := by
  rw [Int.fermatQuotient_eq]
  decide

example := sum_two_pow_div 5 (by decide) (by decide) coprime_two_five
