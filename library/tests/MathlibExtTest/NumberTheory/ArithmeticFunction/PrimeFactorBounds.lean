/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.ArithmeticFunction.PrimeFactorBounds

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

example {n : ℕ} (hn : n ≠ 0) {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → y ≤ (p : ℝ)) : y ^ Ω n ≤ (n : ℝ) :=
  pow_cardFactors_le_of_le_prime_dvd hn hy h

example {n : ℕ} (hn : n ≠ 0) {y : ℝ} (hy : 1 < y)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → y ≤ (p : ℝ)) :
    (n.primeFactorsList.length : ℝ) * Real.log y ≤ Real.log n := by
  have hy' : 0 < y := zero_lt_one.trans hy
  rw [← cardFactors_apply, ← Real.log_pow]
  exact Real.log_le_log (pow_pos hy' _) (pow_cardFactors_le_of_le_prime_dvd hn hy'.le h)

example : (3 : ℝ) ^ Ω 105 ≤ 105 := by
  refine pow_cardFactors_le_of_le_prime_dvd (by decide) (by norm_num) ?_
  intro p hp hd
  have hp₂ := hp.two_le
  have hne : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ 2 ∣ (105 : ℕ)) hd
  exact_mod_cast (show 3 ≤ p by omega)

example {y : ℝ} (hy : 0 ≤ y) : y ^ Ω 1 ≤ 1 := by
  simpa only [Nat.cast_one] using
    pow_cardFactors_le_of_le_prime_dvd (n := 1) (by decide) hy (fun _ hp hd =>
      (hp.ne_one (Nat.dvd_one.mp hd)).elim)

example : (0 : ℝ) ^ Ω 105 ≤ 105 :=
  pow_cardFactors_le_of_le_prime_dvd (by decide) le_rfl fun p _ _ => Nat.cast_nonneg p

example : (¬ ∀ p : ℕ, p.Prime → p ∣ 8 → (3 : ℝ) ≤ (p : ℝ)) ∧ ¬ (3 : ℝ) ^ Ω 8 ≤ 8 := by
  constructor
  · intro h
    have h₂ := h 2 Nat.prime_two (by decide)
    norm_num at h₂
  · change ¬ (3 : ℝ) ^ Ω ((2 : ℕ) ^ 3) ≤ 8
    rw [cardFactors_apply_prime_pow Nat.prime_two]
    norm_num

-- Five lies on the cutoff, so its three occurrences are not small factors.
example : Ω 250 < 1 + 4 := by
  apply cardFactors_lt_add_of_two_cutoffs (z := 2) (y := 5) (by decide) (by norm_num)
    (by norm_num)
  · intro p hp _
    exact_mod_cast hp.two_le
  · have hf := Nat.primeFactorsList_unique (n := 250) (l := [2, 5, 5, 5]) (by decide)
        (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> decide)
    have hlen := (hf.filter fun p : ℕ => decide ((p : ℝ) < 5)).length_eq
    rw [← hlen]
    norm_num [List.filter]
  · norm_num

-- Counting distinct primes instead of occurrences would incorrectly pass this input.
example : ¬ ((16 : ℕ).primeFactorsList.filter fun p : ℕ => decide ((p : ℝ) < 5)).length ≤ 1 := by
  rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.prime_two.primeFactorsList_pow]
  norm_num [List.filter, List.replicate]
