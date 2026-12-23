/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SaitoEtaProductNonnegativeOWR782Problem007
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction PowerSeries
open MathlibExt.NumberTheory.SaitoEtaProductNonnegativeOWR782Problem007Wanted

/-- The three values of the Möbius function give the three shapes of a factor. -/
example (m : ℕ) : moebiusFactor 1 m = (1 - X ^ m)⁻¹ ∧ moebiusFactor 2 m = 1 - X ^ (2 * m) ∧
    moebiusFactor 4 m = 1 := by
  have h2 : moebius 2 = -1 := moebius_apply_prime Nat.prime_two
  have h4 : moebius 4 = 0 := moebius_eq_zero_of_not_squarefree fun h =>
    absurd (Nat.isUnit_iff.mp (h 2 ⟨1, rfl⟩)) (by norm_num)
  simp [moebiusFactor, h2, h4]

/-- At `d m = 0` the inverse of `1 - q ^ 0` is read as `0`. -/
example : moebiusFactor 1 0 = 0 ∧ moebiusFactor 0 5 = 1 := by
  simp [moebiusFactor]

/-- The value at `h = 0`, which the theorem excludes. -/
example : saitoCoeff 0 0 = 1 ∧ saitoCoeff 0 3 = 0 := by
  simp [saitoCoeff]

/-- For `h = 2` the product is `η(2τ)² / η(τ)`, whose expansion starts `1 + q + 0 q² + ⋯`: the
coefficients are not all positive. -/
example : saitoCoeff 2 1 = 1 ∧ saitoCoeff 2 2 = 0 := by
  have h2 : moebius 2 = -1 := moebius_apply_prime Nat.prime_two
  have hd : Nat.divisors 2 = {1, 2} := by decide
  have h (m : ℕ) (hm : m ≠ 0) : (1 - X ^ m : ℚ⟦X⟧)⁻¹ * (1 - X ^ m) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [hm])
  have e (m : ℕ) (hm : m ≠ 0) : (1 - X ^ m : ℚ⟦X⟧)⁻¹ * (1 - X ^ (2 * m)) = 1 + X ^ m := by
    linear_combination (1 + X ^ m) * h m hm
  have p (m : ℕ) (hm : m ≠ 0) : (1 - X ^ (2 * m)) ^ Nat.totient 2 *
      ∏ d ∈ Nat.divisors 2, moebiusFactor d m = (1 - X ^ (2 * m)) * (1 + X ^ m) := by
    simp [hd, moebiusFactor, h2, e m hm]
  constructor
  · rw [saitoCoeff, Finset.Icc_self, Finset.prod_singleton, p 1 one_ne_zero]
    simp [mul_add, sub_mul, coeff_X_pow, coeff_X, ← pow_succ]
  · rw [saitoCoeff, Finset.prod_Icc_succ_top (by norm_num), Finset.Icc_self,
      Finset.prod_singleton, p 1 one_ne_zero, p 2 two_ne_zero]
    ring_nf
    simp [coeff_X_pow, coeff_X]

/-- A level coprime to `6`, and a level divisible by the square of a prime. -/
example (j : ℕ) : 0 ≤ saitoCoeff 35 j ∧ 0 ≤ saitoCoeff 12 j :=
  ⟨saitoEtaProductNonnegative_holds 35 (by norm_num) j,
    saitoEtaProductNonnegative_holds 12 (by norm_num) j⟩
