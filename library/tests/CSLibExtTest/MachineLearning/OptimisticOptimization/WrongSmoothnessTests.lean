/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OptimisticOptimization.WrongSmoothness

/-!
# Tests for what an overestimated smoothness rate costs

* The right rate, `ρ = ρ*`: the exponent is unchanged, `d' = d`.
* `K = 2`, `ρ* = 1/4`, `ρ = 1/2`: at depth `10` the comparison depth is `5`, and the exponent
  grows by exactly `1/2`, `d' = d + 1/2`.
* The grid with `m` rates loses at most `D log 2 / m` in the exponent when `K = 2`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.WrongSmoothness

open Cslib.MachineLearning.OptimisticOptimization HierarchicalPartition

variable {X : Type*}

/-- The right rate: the exponent is unchanged. -/
example {K : ℕ} (P : HierarchicalPartition X K) (f : X → ℝ) {ν ρs d C : ℝ} (hν : 0 ≤ ν)
    (hρs : 0 < ρs) (hρs1 : ρs < 1) (hd : 0 ≤ d)
    (hN : ∀ h : ℕ, (P.nearOptimalCount f (2 * ν * ρs ^ h) h : ℝ) ≤ C * ρs ^ (-(d * h)))
    (h : ℕ) : (P.nearOptimalCount f (2 * ν * ρs ^ h) h : ℝ) ≤ K * C * ρs ^ (-(d * h)) := by
  have := (nearOptimalCount_le_of_larger_rate P f hν hρs hρs1 hd hN).1 ρs le_rfl hρs1 h
  simpa using this

-- `log (1/2) / log (1/4) = 1/2`.
private theorem log_ratio : Real.log (1 / 2) / Real.log (1 / 4) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow]
  have : Real.log (1 / 2) ≠ 0 := by
    rw [one_div, Real.log_inv]; exact neg_ne_zero.2 (Real.log_pos (by norm_num)).ne'
  field_simp
  norm_num

/-- `K = 2`, `ρ* = 1/4`, `ρ = 1/2`: at depth `10` the comparison depth is `5`, so the number of
near-optimal cells at depth `10` for the rate `1/2` is at most `2 ^ 5` times the number at depth
`5` for the rate `1/4`. -/
example (P : HierarchicalPartition X 2) (f : X → ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    P.nearOptimalCount f (2 * ν * (1 / 2) ^ 10) 10 ≤
      2 ^ 5 * P.nearOptimalCount f (2 * ν * (1 / 4) ^ 5) 5 := by
  have h := (nearOptimalCount_le_pow_mul P f hν (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by norm_num) 10).2
  have hfl : ⌊(10 : ℕ) * Real.log (1 / 2) / Real.log (1 / 4)⌋₊ = 5 := by
    rw [mul_div_assoc, log_ratio]
    norm_num
  rw [hfl] at h
  simpa using h

/-- `K = 2`, `ρ* = 1/4`, `ρ = 1/2`: the exponent grows by exactly `1/2`. -/
example : Real.log (2 : ℕ) * (1 / Real.log (1 / (1 / 2)) - 1 / Real.log (1 / (1 / 4))) =
    1 / 2 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e4 : Real.log (1 / (1 / 4) : ℝ) = 2 * Real.log 2 := by
    rw [show (1 / (1 / 4) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [show (1 / (1 / 2) : ℝ) = 2 by norm_num, e4]
  push_cast
  field_simp
  ring

/-- The grid with `m` rates loses at most `D log 2 / m` in the exponent when `K = 2`. -/
example (P : HierarchicalPartition X 2) (f : X → ℝ) {ν ρs d C : ℝ} (hν : 0 ≤ ν)
    (hρs : 0 < ρs) (hρs1 : ρs < 1) (hd : 0 ≤ d)
    (hN : ∀ h : ℕ, (P.nearOptimalCount f (2 * ν * ρs ^ h) h : ℝ) ≤ C * ρs ^ (-(d * h)))
    (m : ℕ) (hm : 1 ≤ m) (D : ℝ) (hD : 1 / Real.log (1 / ρs) ≤ D) :
    ∃ ρ, ρs ≤ ρ ∧ ρ < 1 ∧ ∀ h : ℕ, (P.nearOptimalCount f (2 * ν * ρ ^ h) h : ℝ) ≤
      2 * C * ρ ^ (-((d + D * Real.log 2 / m) * h)) := by
  obtain ⟨i, -, h1, h2, h3⟩ :=
    (nearOptimalCount_le_of_larger_rate P f hν hρs hρs1 hd hN).2 m D hm hD
  exact ⟨_, h1, h2, fun h ↦ by simpa using h3 h⟩

end CSLibExtTest.MachineLearning.OptimisticOptimization.WrongSmoothness
