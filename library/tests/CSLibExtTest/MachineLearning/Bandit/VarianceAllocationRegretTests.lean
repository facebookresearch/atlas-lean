/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.VarianceAllocationRegret
import Mathlib.Tactic

/-!
# Adaptive allocation with an arm of zero variance, the regret: tests

* The rewards of a sequence `ω ∈ {0, 1}^3`: `bern ![true, false, true]` gives `1, 0, 1` and then
  `0`.
* With `c = 10` and every `n ≥ 10⁹`, the run that pulls the first arm on ties has regret between
  `(10 n)^{2/3} / (20 n²)` and `2 (10 n)^{2/3} / n²`; for `n = 10⁹` these are at least
  `1/(2·10¹³)` and at most `2/10¹¹`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.VarianceAllocationRegretTests

open Finset Cslib.MachineLearning.Bandit.VarianceAllocation

/-- The rewards of the sequence `(true, false, true)` are `1, 0, 1`, and `0` after. -/
example : bern ![true, false, true] 0 = 1 ∧ bern ![true, false, true] 1 = 0 ∧
    bern ![true, false, true] 2 = 1 ∧ bern ![true, false, true] 5 = 0 := by
  simp [bern]

/-- For `n ≥ 10⁹`, `64 log n + 200 ≤ (10 n)^{2/3}`: with `u = n^{1/3} ≥ 1000`,
`log n ≤ 3 u` and `(10 n)^{2/3} ≥ u²`. -/
theorem log_le_ten {n : ℕ} (hn : (10 : ℝ) ^ 9 ≤ n) :
    64 * Real.log n + 200 ≤ ((10 : ℝ) * n) ^ ((2 : ℝ) / 3) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set u := (n : ℝ) ^ ((1 : ℝ) / 3) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hn0 _
  have hu3 : u ^ 3 = n := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hu1000 : 1000 ≤ u := by
    by_contra h
    push Not at h
    have : u ^ 3 < 1000 ^ 3 := pow_lt_pow_left₀ h hu0 (by norm_num)
    rw [hu3] at this
    linarith
  have hlog : Real.log n ≤ 3 * u := by
    have := Real.log_le_rpow_div hn0 (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [← hu] at this
    linarith
  have hsq : u ^ 2 ≤ ((10 : ℝ) * n) ^ ((2 : ℝ) / 3) := by
    have e : u ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
      norm_num
    rw [e]
    exact Real.rpow_le_rpow hn0 (by linarith) (by norm_num)
  nlinarith

/-- With `c = 10`, for every `n ≥ 10⁹` the run that pulls the first arm on ties has regret between
`(10 n)^{2/3} / (20 n²)` and `2 (10 n)^{2/3} / n²`. -/
theorem regret_run_ten {n : ℕ} (hn : (10 : ℝ) ^ 9 ≤ n) :
    (∑ ω : Fin n → Bool, (empMean (bern ω) (run (bern ω) 10 n) - 1 / 2) ^ 2) / 2 ^ n -
        1 / (4 * ((n : ℝ) - 1)) ∈
      Set.Icc (((10 : ℝ) * n) ^ ((2 : ℝ) / 3) / (20 * (n : ℝ) ^ 2))
        (2 * ((10 : ℝ) * n) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ 2) := by
  obtain ⟨hna, hreg⟩ := loss_sub_mem_Icc (c := 10) (by norm_num)
  exact hreg n (by nlinarith) (log_le_ten hn) (fun x ↦ run x 10)
    (fun x ↦ (count_le x (by norm_num)).1) fun x x' j h ↦ hna x x' j n h

/-- For `n = 10⁹` the two bounds are at least `1/(2·10¹³)` and at most `2/10¹¹`, since
`10⁶ ≤ (10¹⁰)^{2/3} ≤ 10⁷`. -/
example : (1 : ℝ) / (2 * 10 ^ 13) ≤
      ((10 : ℝ) * ((10 ^ 9 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) / (20 * ((10 ^ 9 : ℕ) : ℝ) ^ 2) ∧
    2 * ((10 : ℝ) * ((10 ^ 9 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) / ((10 ^ 9 : ℕ) : ℝ) ^ 2 ≤
      2 / 10 ^ 11 := by
  set x := ((10 : ℝ) * ((10 ^ 9 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hx3 : x ^ 3 = 10 ^ 20 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlo : 10 ^ 6 ≤ x := by
    by_contra h
    push Not at h
    have : x ^ 3 < (10 ^ 6) ^ 3 := pow_lt_pow_left₀ h hx0 (by norm_num)
    rw [hx3] at this
    norm_num at this
  have hhi : x ≤ 10 ^ 7 := by
    by_contra h
    push Not at h
    have : (10 ^ 7) ^ 3 < x ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hx3] at this
    norm_num at this
  push_cast
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith

end CSLibExtTest.MachineLearning.Bandit.VarianceAllocationRegretTests
