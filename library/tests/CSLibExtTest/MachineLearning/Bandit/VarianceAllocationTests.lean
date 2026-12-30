/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.VarianceAllocation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Adaptive allocation with an arm of zero variance: tests

* The alternating rewards `0, 1, 0, 1, …` and `c = 1`: the run that pulls the first arm on ties
  pulls the first arm in round `5`, the second in round `6` and the first in round `7`, because
  `(1/4 + 1/√2)/2 ≥ 1/(2√2) > (2/9 + 1/√3)/3 ≥ 1/(3√3)`.
* With the constant `c = 3 √(5 log n / 4)` of the confidence parameter `δ = n^{-5/2}`, every run
  on rewards in `[0, 1]` pulls the second arm at least `n^{2/3}/5` times, for every `n ≥ 6`.
* On the alternating rewards, every empirical variance of at least two rewards is at least `2/9`,
  so for `n ≥ 6` every run pulls the second arm at most `max(2, 1 + (9 c n / 2)^{2/3})` times.
-/

namespace CSLibExtTest.MachineLearning.Bandit.VarianceAllocationTests

open Finset Cslib.MachineLearning.Bandit.VarianceAllocation

-- The alternating rewards `0, 1, 0, 1, …`.
private def alt : ℕ → ℝ := fun i ↦ ((i % 2 : ℕ) : ℝ)

-- The sum of the first `s` alternating rewards is `⌊s/2⌋`.
private theorem sum_alt (s : ℕ) : ∑ i ∈ range s, alt i = ((s / 2 : ℕ) : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ih, alt, show (s + 1) / 2 = s / 2 + s % 2 by omega]
    push_cast
    ring

-- The squares of the alternating rewards are the rewards.
private theorem alt_sq (i : ℕ) : alt i ^ 2 = alt i := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [alt, h]

/-- The empirical variance of the first `s ≥ 2` alternating rewards is at least `2/9`. -/
theorem empVar_alt {s : ℕ} (hs : 2 ≤ s) : 2 / 9 ≤ empVar alt s := by
  have hsq : ∑ i ∈ range s, alt i ^ 2 = ((s / 2 : ℕ) : ℝ) := by
    simp_rw [alt_sq]
    exact sum_alt s
  simp only [empVar, Cslib.MachineLearning.UCB.empMean, hsq, sum_alt]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' s
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [show 2 * k / 2 = k by omega]
    push_cast
    rw [div_le_iff₀ (by norm_num)]
    field_simp
    nlinarith
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [show (2 * k + 1) / 2 = k by omega]
    push_cast
    rw [div_pow, le_sub_iff_add_le, div_add_div _ _ (by norm_num) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### The first rounds of a run -/

private theorem sqrt_two_bounds : 1.414 < √(2 : ℝ) ∧ √(2 : ℝ) < 1.415 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem sqrt_three_bounds : 1.732 < √(3 : ℝ) ∧ √(3 : ℝ) < 1.733 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem empVar_alt_two : empVar alt 2 = 1 / 4 := by
  simp [empVar, Cslib.MachineLearning.UCB.empMean, sum_range_succ, alt]
  norm_num

private theorem empVar_alt_three : empVar alt 3 = 2 / 9 := by
  simp [empVar, Cslib.MachineLearning.UCB.empMean, sum_range_succ, alt]
  norm_num

-- The values of the run before round `5`.
private theorem run_four : run alt 1 4 = 2 := by simp [run]

/-- On the alternating rewards with `c = 1`, the run that pulls the first arm on ties pulls the
first arm in round `5` (`run alt 1 5 = 3`), the second in round `6` and the first in round `7`. -/
theorem run_alt : run alt 1 5 = 3 ∧ run alt 1 6 = 3 ∧ run alt 1 7 = 4 := by
  obtain ⟨a1, a2⟩ := sqrt_two_bounds
  obtain ⟨b1, b2⟩ := sqrt_three_bounds
  have e2 : 0.7067 < 1 / √(2 : ℝ) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have e3 : 1 / √(3 : ℝ) < 0.5774 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have h5 : run alt 1 5 = 3 := by
    have hc : chIndex 1 0 (4 - 2) ≤ chIndex 1 (empVar alt 2) 2 := by
      simp only [chIndex, empVar_alt_two, show (4 : ℕ) - 2 = 2 from rfl, Nat.cast_ofNat]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    rw [run]
    simp only [show ¬ (4 + 1 ≤ 4) by norm_num, ↓reduceIte, run_four]
    simp only [hc, ↓reduceIte]
  have h6 : run alt 1 6 = 3 := by
    have hc : ¬ chIndex 1 0 (5 - 3) ≤ chIndex 1 (empVar alt 3) 3 := by
      simp only [chIndex, empVar_alt_three, show (5 : ℕ) - 3 = 2 from rfl, Nat.cast_ofNat]
      push Not
      linarith
    rw [run]
    simp only [show ¬ (5 + 1 ≤ 4) by norm_num, ↓reduceIte, h5]
    simp only [hc, ↓reduceIte]
  refine ⟨h5, h6, ?_⟩
  have hc : chIndex 1 0 (6 - 3) ≤ chIndex 1 (empVar alt 3) 3 := by
    simp only [chIndex, empVar_alt_three, show (6 : ℕ) - 3 = 3 from rfl, Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    linarith
  rw [run]
  simp only [show ¬ (6 + 1 ≤ 4) by norm_num, ↓reduceIte, h6]
  simp only [hc, ↓reduceIte]

/-! ### Instances of the theorems -/

/-- With the constant `c = 3 √(5 log n / 4)` of the confidence parameter `δ = n^{-5/2}`, for which
`3 √(log (1/δ) / 2) = c`, every run on rewards in `[0, 1]` pulls the second arm `N₂` times with
`N₂³ ≥ n² / 125` after `n ≥ 6` rounds. -/
example {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 6 ≤ n) {T : ℕ → ℕ}
    (hrun : IsRun x (3 * √(5 * Real.log n / 4)) T) :
    (n : ℝ) ^ 2 ≤ 125 * ((n - T n : ℕ) : ℝ) ^ 3 := by
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hc : 1 ≤ √(5 * Real.log n / 4) := Real.one_le_sqrt.2 (by linarith)
  exact (hrun.count_ge hx (by positivity) hn).2.1 (by linarith)

/-- On the alternating rewards, every run with `c > 0` pulls the second arm `N₂ ≤ 2` times or
`(N₂ - 1)³ (2/9)² ≤ c² n²` times, after `n ≥ 6` rounds. -/
example {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 6 ≤ n) {T : ℕ → ℕ} (hrun : IsRun alt c T) :
    n - T n ≤ 2 ∨ ((n - T n - 1 : ℕ) : ℝ) ^ 3 * (2 / 9) ^ 2 ≤ c ^ 2 * (n : ℝ) ^ 2 :=
  (hrun.count_ge (fun i ↦ by
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [alt, h]) hc hn).2.2 (2 / 9) 2
    (by norm_num) fun s hs _ ↦ empVar_alt hs

/-- The run that pulls the first arm on ties is a run, so the bounds apply to it: after `7`
rounds on the alternating rewards with `c = 1`, the counts are `N₁ = 4` and `N₂ = 3`, and
`N₂ ≤ N₁ + 1`. -/
example : 7 - run alt 1 7 ≤ run alt 1 7 + 1 :=
  ((count_le alt one_pos).2 _ (count_le alt one_pos).1 7 (by norm_num)).1

end CSLibExtTest.MachineLearning.Bandit.VarianceAllocationTests
