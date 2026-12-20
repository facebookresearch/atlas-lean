/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.LinearGrowthRate
import Mathlib.Tactic.NormNum

/-! Tests for the linear growth rate on concrete parameters: the viscoelastic case `We = 1`,
`μs = 1 / 2` (so `λ₂ = 1 / 2`), `k = 1 / 2` with wave-number factor `3 / 16` and strictly
positive radicand, and the Maxwell case `μs = 0` at the same `We` and `k` with nonzero
denominator, each satisfying the dispersion relation, plus the corollary value `1 / 15` of
the Maxwell growth rate. -/

namespace DomainsTest.Biology.LinearGrowthRate

open WantedExt.Biology.LinearGrowthRateWanted

/-- Viscoelastic case `We = 1`, `μs = 1 / 2` (so `λ₂ = 1 / 2`), `k = 1 / 2`: the growth rate
is the plus-square-root branch and satisfies the dispersion relation. -/
example : linearGrowthRate 1 (1/2) (1/2) =
      (-(3 - waveNumberFactor (1/2) * 1) +
        Real.sqrt ((3 - waveNumberFactor (1/2) * 1) ^ 2 +
          12 * (1/2) * waveNumberFactor (1/2))) / (6 * (1/2)) ∧
    3 * (1/2) * (linearGrowthRate 1 (1/2) (1/2)) ^ 2 +
      (3 - waveNumberFactor (1/2) * 1) * linearGrowthRate 1 (1/2) (1/2) -
      waveNumberFactor (1/2) = 0 := by
  have hs : waveNumberFactor (1/2 : ℝ) = 3/16 := by unfold waveNumberFactor; norm_num
  have hD : 0 ≤ (3 - waveNumberFactor (1/2 : ℝ) * 1) ^ 2 +
      12 * (1/2 : ℝ) * waveNumberFactor (1/2) := by
    rw [hs]; norm_num
  exact (linear_growth_rate (We := (1:ℝ)) (μs := (1/2:ℝ)) (lambda2 := (1/2:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 (1/2)
    (by norm_num) (by norm_num) hD

/-- Maxwell case `μs = 0` (so `λ₂ = 0`) at `We = 1`, `k = 1 / 2`: the growth rate is the
Maxwell formula and satisfies the dispersion relation. -/
example : linearGrowthRate 1 0 (1/2) =
      waveNumberFactor (1/2) / (3 - 1 * waveNumberFactor (1/2)) ∧
    3 * (0:ℝ) * (linearGrowthRate 1 0 (1/2)) ^ 2 +
      (3 - waveNumberFactor (1/2) * 1) * linearGrowthRate 1 0 (1/2) -
      waveNumberFactor (1/2) = 0 := by
  have hs : waveNumberFactor (1/2 : ℝ) = 3/16 := by unfold waveNumberFactor; norm_num
  have hden : (3:ℝ) - 1 * waveNumberFactor (1/2) ≠ 0 := by rw [hs]; norm_num
  exact ((linear_growth_rate (We := (1:ℝ)) (μs := (0:ℝ)) (lambda2 := (0:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 rfl).2 (1/2)
    (by norm_num) hden

/-- Corollary of the Maxwell instance: the growth rate at `We = 1`, `μs = 0`, `k = 1 / 2`
is `(3 / 16) / (45 / 16) = 1 / 15`. -/
example : linearGrowthRate 1 (0:ℝ) (1/2) = 1/15 := by
  have hs : waveNumberFactor (1/2 : ℝ) = 3/16 := by unfold waveNumberFactor; norm_num
  have hden : (3:ℝ) - 1 * waveNumberFactor (1/2) ≠ 0 := by rw [hs]; norm_num
  have h := ((linear_growth_rate (We := (1:ℝ)) (μs := (0:ℝ)) (lambda2 := (0:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 rfl).2 (1/2)
    (by norm_num) hden
  have h1 := h.1
  rw [hs] at h1
  norm_num at h1
  exact h1

end DomainsTest.Biology.LinearGrowthRate
