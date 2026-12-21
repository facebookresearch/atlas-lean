/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorsShortIntervalPrimePowLargeSieve
import Mathlib.Tactic

/-!
# A sieve with two omitted residues modulo four

The modulus four contributes weight one in addition to the unit term; the modulus two
contributes zero because its exponent is not the specified exponent two.
-/

namespace MathlibExtTest.NumberTheory.DivisorsShortIntervalPrimePowLargeSieve

example : (({-2, -1, 2, 3, 26, 27} : Finset ℤ).card : ℝ) ≤ (32 + 4 ^ 2) / 2 := by
  let M : Finset ℤ := {-2, -1, 2, 3, 26, 27}
  have interval (m : ℤ) (hm : m ∈ M) : -2 ≤ m ∧ m < -2 + (32 : ℕ) := by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have avoid (m : ℤ) (hm : m ∈ M) : m % (2 : ℤ) ^ 2 ∉ ({0, 1} : Finset ℤ) := by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h := MetaMathlibExt.card_le_of_avoids_residues_primePow M 32 (by decide) (-2)
    interval {2} (by norm_num) (fun _ => 2) (by simp) (fun _ => {0, 1})
    (by norm_num) (by norm_num) (by simpa using avoid) 4 (by norm_num)
  apply h.trans_eq
  have hI : Finset.Icc 1 ⌊(4 : ℝ)⌋₊ = {1, 2, 3, 4} := by
    calc Finset.Icc 1 ⌊(4 : ℝ)⌋₊ = Finset.Icc 1 4 := by norm_num
         _ = _ := by decide
  have hf₂ : Nat.primeFactors 2 = {2} := Nat.prime_two.primeFactors
  have hf₃ : Nat.primeFactors 3 = {3} := Nat.prime_three.primeFactors
  have hf₄ : Nat.primeFactors 4 = {2} := by
    change (2 * 2 : ℕ).primeFactors = _
    rw [Nat.primeFactors_mul (by decide) (by decide), hf₂]
    simp
  have he₂ : Nat.factorization 2 2 = 1 := Nat.prime_two.factorization_self
  have he₄ : Nat.factorization 4 2 = 2 := by
    change (2 * 2 : ℕ).factorization 2 = 2
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, he₂]
  rw [hI]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ {2, 3, 4}),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ {3, 4}), Finset.sum_insert (by decide : (3 : ℕ) ∉ {4}),
    Finset.sum_singleton, Nat.primeFactors_one, hf₂, hf₃, hf₄, Finset.prod_empty,
    Finset.prod_singleton, he₂, he₄]
  norm_num

end MathlibExtTest.NumberTheory.DivisorsShortIntervalPrimePowLargeSieve
