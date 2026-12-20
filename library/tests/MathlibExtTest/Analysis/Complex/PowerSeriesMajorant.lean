/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.PowerSeriesMajorant
import Mathlib.Analysis.SpecificLimits.Normed

open Complex Metric

-- Source: The upper bound is posed as an exercise in Jiří Lebl, Basic Analysis II, v6.3,
-- §11.3, Exercise 11.3.11, p. 162 (https://www.jirka.org/ra/realanal2.pdf).
example {f : ℂ → ℂ} {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (hs : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n => c n * z ^ n) (f z)) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1 / (1 - ‖z‖) := by
  intro z hz
  rw [one_div]
  exact (hs z hz).norm_le_of_bounded (hasSum_geometric_of_lt_one (norm_nonneg z)
    (mem_ball_zero_iff.mp hz)) (fun n => by
      simpa [norm_mul, norm_pow] using
        mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg z) n))

-- Apply Mathlib's geometric distance estimate to partial sums. This is not in Lebl's exercise.
private theorem remainder_bound {c : ℕ → ℂ} {M : ℝ} (hc : ∀ n, ‖c n‖ ≤ M)
    {z s : ℂ} (hz : ‖z‖ < 1) (hs : HasSum (fun n => c n * z ^ n) s) (N : ℕ) :
    ‖s - ∑ n ∈ Finset.range N, c n * z ^ n‖ ≤ M * ‖z‖ ^ N / (1 - ‖z‖) := by
  let P (k : ℕ) := ∑ n ∈ Finset.range k, c n * z ^ n
  have inc (k : ℕ) : dist (P k) (P (k + 1)) ≤ M * ‖z‖ ^ k := by
    simpa [P, Finset.sum_range_succ, dist_comm (P k), dist_eq_norm, norm_mul, norm_pow] using
      mul_le_mul_of_nonneg_right (hc k) (pow_nonneg (norm_nonneg z) k)
  simpa only [dist_comm (P N), dist_eq_norm, P] using
    dist_le_of_le_geometric_of_tendsto ‖z‖ M hz inc hs.tendsto_sum_nat N

-- Concrete tail bound at radius one half after the constant, linear, and quadratic terms.
example {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {s : ℂ}
    (hs : HasSum (fun n => c n * (1 / 2 : ℂ) ^ n) s) :
    ‖s - ∑ n ∈ Finset.range 3, c n * (1 / 2 : ℂ) ^ n‖ ≤ 1 / 4 := by
  have h := remainder_bound hc (z := (1 / 2 : ℂ)) (by norm_num) hs 3
  norm_num at h ⊢
  exact h

-- Sharpness at the center does not require division by zero to define the rotation.
example : ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 1) ∧ ‖f 0‖ = 1 := by
  obtain ⟨f, _, hf, _, _, he⟩ := exists_power_series_attaining_geometric_bound (z := 0) (by simp)
  exact ⟨f, hf, by simpa using he⟩

-- Pointwise sharpness is not restricted to a positive real argument.
example : ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 1) ∧ ‖f (I / 2)‖ = 2 := by
  obtain ⟨f, _, hf, _, _, he⟩ := exists_power_series_attaining_geometric_bound (z := I / 2)
    (by norm_num [mem_ball_zero_iff])
  exact ⟨f, hf, by norm_num at he; exact he⟩
