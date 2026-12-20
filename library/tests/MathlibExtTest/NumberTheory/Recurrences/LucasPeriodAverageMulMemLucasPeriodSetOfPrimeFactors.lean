/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMulMemLucasPeriodSetOfPrimeFactors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for multiplying period-set members

Concrete instances of `mul_mem_lucasPeriodSet_of_primeFactors`: the Fibonacci parameters
at `n = 24` with multipliers `2` and `12`, a sum divisibility corollary at `48`, and the
`P - Q - 1 = 0` case at `n = 1`.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageMulMemLucasPeriodSetOfPrimeFactors

open MetaMathlibExt in
private theorem fib_mem_lucasPeriodSet : 24 ∈ lucasPeriodSet fibonacciLucasParams := by
  have h24 : lucasU fibonacciLucasParams 24 = 46368 := rfl
  have h25 : lucasU fibonacciLucasParams 25 = 75025 := rfl
  have hq : fibonacciLucasParams.q = -1 := rfl
  refine ⟨by decide, ?_, ?_⟩
  · rw [hq]
    exact ⟨0, -1, by norm_num⟩
  · apply (lucasUPeriod_dvd_iff fibonacciLucasParams 24 24).mpr
    constructor
    · rw [h24]
      exact ⟨1932, by norm_num⟩
    · rw [h25]
      exact ⟨3126, by norm_num⟩

open MetaMathlibExt in
private theorem prime_dvd_two_dvd_24 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 2 → ℓ ∣ 24 := by
  intro ℓ hℓ h
  rcases (Nat.dvd_prime Nat.prime_two).mp h with rfl | rfl
  · exact absurd hℓ Nat.not_prime_one
  · decide

open MetaMathlibExt in
private theorem prime_dvd_twelve_dvd_24 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 12 → ℓ ∣ 24 := by
  intro ℓ hℓ h
  have h2 := hℓ.two_le
  have hle := Nat.le_of_dvd (by decide) h
  interval_cases ℓ <;> first
    | decide
    | exact absurd h (by decide)

open MetaMathlibExt in
private theorem fib_sum_factor : fibonacciLucasParams.p - fibonacciLucasParams.q - 1 = 1 :=
  rfl

open MetaMathlibExt in
private theorem fib_case :
    fibonacciLucasParams.p - fibonacciLucasParams.q - 1 ≠ 0 ∧
      IsCoprime (fibonacciLucasParams.p - fibonacciLucasParams.q - 1) ((24 : ℕ) : ℤ) := by
  rw [fib_sum_factor]
  exact ⟨by decide, isCoprime_one_left⟩

open MetaMathlibExt in
private theorem test_two : 2 * 24 ∈ lucasPeriodSet fibonacciLucasParams ∧
    2 * 24 ∈ lucasAverageSet fibonacciLucasParams ∧
    lucasAllAveragesIntegral fibonacciLucasParams (2 * 24) := by
  have h := mul_mem_lucasPeriodSet_of_primeFactors fibonacciLucasParams 2 24 (by decide)
    fib_mem_lucasPeriodSet prime_dvd_two_dvd_24
  obtain ⟨hmem, havg⟩ := h.2 (Or.inl fib_case)
  exact ⟨h.1, hmem, havg⟩

open MetaMathlibExt in
private theorem test_twelve : 12 * 24 ∈ lucasPeriodSet fibonacciLucasParams ∧
    12 * 24 ∈ lucasAverageSet fibonacciLucasParams ∧
    lucasAllAveragesIntegral fibonacciLucasParams (12 * 24) := by
  have h := mul_mem_lucasPeriodSet_of_primeFactors fibonacciLucasParams 12 24 (by decide)
    fib_mem_lucasPeriodSet prime_dvd_twelve_dvd_24
  obtain ⟨hmem, havg⟩ := h.2 (Or.inl fib_case)
  exact ⟨h.1, hmem, havg⟩

open MetaMathlibExt in
example : ((48 : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 48, lucasU fibonacciLucasParams i := by
  have h48 : 2 * 24 = 48 := rfl
  have h := test_two.2.1
  rw [h48] at h
  exact h.2

open MetaMathlibExt in
private def params_two_one : LucasSequenceParams := ⟨2, 1, by decide⟩

open MetaMathlibExt in
private theorem one_mem_lucasPeriodSet_params_two_one :
    1 ∈ lucasPeriodSet params_two_one := by
  refine ⟨by decide, isCoprime_one_left, ?_⟩
  exact (lucasUPeriod_dvd_iff params_two_one 1 1).mpr ⟨one_dvd _, one_dvd _⟩

open MetaMathlibExt in
example : 1 * 1 ∈ lucasAverageSet params_two_one ∧
    lucasAllAveragesIntegral params_two_one (1 * 1) := by
  have hpq : params_two_one.p - params_two_one.q - 1 = 0 := rfl
  have hq : params_two_one.q - 1 = 0 := rfl
  have h := mul_mem_lucasPeriodSet_of_primeFactors params_two_one 1 1 (by decide)
    one_mem_lucasPeriodSet_params_two_one (fun ℓ _ h => h)
  have hcase : params_two_one.p - params_two_one.q - 1 = 0 ∧
      IsCoprime (params_two_one.q - 1) ((1 : ℕ) : ℤ) := by
    refine ⟨hpq, ?_⟩
    rw [hq]
    exact ⟨0, 1, by norm_num⟩
  exact h.2 (Or.inr hcase)

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageMulMemLucasPeriodSetOfPrimeFactors
