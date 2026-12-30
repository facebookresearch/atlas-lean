/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.CleanRecord

/-!
# Tests for a clean record of tests

One test and one use, with $1/4$ at the failure probability $1/2$; the failure probabilities $0$ and
$1$; as many uses as tests, with $1/4$; the level $1/20$ with $299$ and $298$ tests, the log bound
and the Clopper–Pearson endpoint; and the uniform prior, with the next use, the next $n + 1$ uses,
three clean tests and the integral form. Every hypothesis is proved.
-/

open Cslib.MachineLearning.CleanRecord Cslib.MachineLearning.Bayesian Real MeasureTheory
  ProbabilityTheory

namespace CleanRecordTests

/-! ### One test and one use -/

-- With one test and one use, a clean test followed by a failure has probability at most `1/4`,
-- attained at the failure probability `1/2`.
example : (1 - 1 / 2 : ℝ) ^ 1 * (1 - (1 - 1 / 2) ^ 1) = 1 / 4 ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → (1 - p) ^ 1 * (1 - (1 - p) ^ 1) ≤ 1 / 4 := by
  refine ⟨by norm_num, fun p hp0 hp1 => ?_⟩
  have h := (clean_then_fail_le (n := 1) (m := 1)).2.1 p hp0 hp1
  norm_num at h
  norm_num
  linarith

/-! ### Failure probabilities `0` and `1` -/

-- A clean record followed by a failure has probability `0` when the uses never fail, and when they
-- always fail and there is at least one test.
example {n m : ℕ} (hn : 1 ≤ n) :
    (∑ x : (Fin n → Bool) × (Fin m → Bool),
        ((∏ i, if x.1 i then (0 : ℝ) else 1 - 0) * ∏ j, if x.2 j then (0 : ℝ) else 1 - 0) *
          (if (∀ i, x.1 i = false) ∧ ∃ j, x.2 j = true then 1 else 0)) = 0 ∧
    (∑ x : (Fin n → Bool) × (Fin m → Bool),
        ((∏ i, if x.1 i then (1 : ℝ) else 1 - 1) * ∏ j, if x.2 j then (1 : ℝ) else 1 - 1) *
          (if (∀ i, x.1 i = false) ∧ ∃ j, x.2 j = true then 1 else 0)) = 0 := by
  have h := (clean_then_fail_le (n := n) (m := m)).1
  refine ⟨?_, ?_⟩
  · rw [h 0]
    simp
  · rw [h 1, sub_self, zero_pow (by omega), zero_mul]

/-! ### As many uses as tests -/

-- With as many uses as tests, a clean record followed by a failure has probability at most `1/4`,
-- and at most `1/e`.
example {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (n + n) * ((n : ℝ) / (n + n)) ^ ((n : ℝ) / n) = 1 / 4 ∧
    (n : ℝ) / (n + n) * ((n : ℝ) / (n + n)) ^ ((n : ℝ) / n) ≤ n / (exp 1 * n) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  refine ⟨?_, (clean_then_fail_le (n := n) (m := n)).2.2.2 hn⟩
  rw [div_self hn0, rpow_one]
  field_simp
  ring

/-! ### The level `1/20` and the failure probability `1/100` -/

-- `299` clean tests are enough to reject a failure probability of `1/100` at the level `1/20`, and
-- `298` are not.
example : (1 - 1 / 100 : ℝ) ^ 299 ≤ 1 / 20 ∧ ¬ (1 - 1 / 100 : ℝ) ^ 298 ≤ 1 / 20 :=
  ⟨(clean_tests_one_percent 299).2 le_rfl, fun h => by
    have := (clean_tests_one_percent 298).1 h
    omega⟩

-- After `299` clean tests, the smallest failure probability rejected at the level `1/20` is at
-- most `1/100` and at most `log 20 / 299`; it is the upper Clopper–Pearson endpoint for no failure
-- at the level `1/10`.
example : 1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 299) ≤ 1 / 100 ∧
    1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 299) ≤ log 20 / 299 ∧
    MathlibExt.Probability.Statistics.ExactTests.clopperPearsonUpper 299 0 (1 / 10) =
      1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / 299) := by
  obtain ⟨h1, h2, h3⟩ := clean_record_test (n := 299) (by norm_num) (δ := 1 / 20) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have := (h1 (1 / 100) (by norm_num) (by norm_num)).1 ((clean_tests_one_percent 299).2 le_rfl)
    norm_num at this ⊢
    exact this
  · have := h2 (by norm_num)
    norm_num at this ⊢
    exact this
  · have := h3 (by norm_num)
    norm_num at this ⊢
    exact this

/-! ### A uniform prior -/

-- With a uniform prior, after `n` clean tests the next use is right with probability
-- `(n + 1)/(n + 2)`, and the next `n + 1` uses are all right with probability `1/2`.
example (n : ℕ) :
    haveI := isProbabilityMeasureBeta (zero_lt_one' ℝ) (zero_lt_one' ℝ)
    (binomialKernel 1 ∘ₘ ((binomialKernel n)†(betaMeasure 1 1)) n) {1} =
      ENNReal.ofReal ((n + 1) / (n + 2)) ∧
    (binomialKernel (n + 1) ∘ₘ ((binomialKernel n)†(betaMeasure 1 1)) n) {n + 1} =
      ENNReal.ofReal (1 / 2) := by
  have := isProbabilityMeasureBeta (zero_lt_one' ℝ) (zero_lt_one' ℝ)
  refine ⟨?_, ?_⟩
  · rw [(uniform_prior_next_uses n 1).2.1]
    congr 1
    push_cast
    ring
  · rw [(uniform_prior_next_uses n (n + 1)).2.1]
    congr 1
    push_cast
    field_simp
    ring

-- With a uniform prior, `3` clean tests have probability `1/4`, and the integral form gives `3/4`
-- for the next use after `2` clean tests.
example : (binomialKernel 3 ∘ₘ betaMeasure 1 1) {3} = ENNReal.ofReal (1 / 4) ∧
    (∫ θ in (0 : ℝ)..1, θ ^ (2 + 1)) / (∫ θ in (0 : ℝ)..1, θ ^ 2) = 3 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [(uniform_prior_next_uses 3 0).1]
    norm_num
  · rw [(uniform_prior_next_uses 2 1).2.2]
    norm_num

end CleanRecordTests
