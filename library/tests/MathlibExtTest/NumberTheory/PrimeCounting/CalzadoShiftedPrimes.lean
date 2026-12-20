/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.PrimeCounting.CalzadoShiftedPrimes

/-!
# Tests for the progression bound on sifted shifted primes
-/

open Classical Filter

-- A negative shift, natural cutoffs, and the prime-modulus form of the denominator.
example : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ ℓ : ℕ, ℓ.Prime →
    (N : ℝ) ^ ((1 : ℝ) / 5) < ℓ → ℓ ≤ Real.sqrt N →
    (((Finset.range (N + 1)).filter (fun n : ℕ => n.Prime ∧ (ℓ : ℤ) ∣ (n : ℤ) - 2 ∧
      ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) - 2)).card : ℝ)
      ≤ C * N / (((ℓ : ℝ) - 1) * Real.log N ^ 2) := by
  obtain ⟨C, hC⟩ := MetaMathlibExt.calzado_shifted_primes_sifted_multiple_le (-2)
    ⟨-1, by norm_num⟩ (by norm_num)
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hC] with N hN
  intro ℓ hp hlo hhi
  rw [Real.sqrt_eq_rpow] at hhi
  simpa only [Nat.floor_natCast, sub_eq_add_neg, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one] using hN ℓ hp hlo hhi

-- At x = 3^5, the factor 3 of 11 - 26 = -15 is allowed: the cutoff is strict.
example : 11 ∈ (Finset.range (243 + 1)).filter (fun n : ℕ => n.Prime ∧ (5 : ℤ) ∣ (n : ℤ) - 26 ∧
    ∀ q : ℕ, q.Prime → (q : ℝ) < (243 : ℝ) ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) - 26) := by
  refine Finset.mem_filter.mpr ⟨by decide, by decide, by decide, ?_⟩
  intro q hp hq
  rw [show (243 : ℝ) = (3 : ℝ) ^ (5 : ℕ) by norm_num,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3)] at hq
  norm_num at hq
  have hlt : q < 3 := by exact_mod_cast hq
  have : q = 2 := by have := hp.two_le; omega
  subst q
  decide
