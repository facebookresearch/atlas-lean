/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.ObrienFlemingSpending

@[expose] public section

open ProbabilityTheory MathlibExt.Probability.Statistics.MultipleTesting

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.ObrienFlemingSpending

/-- The standard normal cdf at its quantile of order `u ∈ (0, 1)` is `u`. -/
private theorem cdf_cdfQuantile_std {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) u) = u :=
  cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) hu

/-- Two-sided: the function spends nothing at information time `0` and the whole level `α` at
time `1`. -/
example (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) (if false then 1 / 2 else 1)) :
    (obrienFlemingSpending false α hα).1 0 = 0 ∧ (obrienFlemingSpending false α hα).1 1 = α := by
  obtain ⟨h0, h1⟩ := (obrienFlemingSpending false α hα).2
  refine ⟨h0, ?_⟩
  have hα' : 0 < α ∧ α < 1 := by simpa using hα
  have hu : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [h1 1 ⟨one_pos, le_rfl⟩]
  simp only [Bool.false_eq_true, ↓reduceIte, Real.sqrt_one, div_one]
  rw [cdf_cdfQuantile_std hu]
  ring

/-- One-sided: the function spends nothing at information time `0` and the whole level `α` at
time `1`. -/
example (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) (if true then 1 / 2 else 1)) :
    (obrienFlemingSpending true α hα).1 0 = 0 ∧ (obrienFlemingSpending true α hα).1 1 = α := by
  obtain ⟨h0, h1⟩ := (obrienFlemingSpending true α hα).2
  refine ⟨h0, ?_⟩
  have hα' : 0 < α ∧ α < 1 / 2 := by simpa using hα
  have hu : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [h1 1 ⟨one_pos, le_rfl⟩]
  simp only [↓reduceIte, Real.sqrt_one, div_one]
  rw [cdf_cdfQuantile_std hu]
  ring

/-- The general function, beyond the statement's times and levels: at time `4`, two-sided, it is
`2 - 2 Φ(z / 2)`, for every real `α`. -/
example (α : ℝ) :
    obrienFlemingSpendingFun false α 4 =
      2 - 2 * cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) (1 - α / 2) / 2) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [obrienFlemingSpendingFun_of_pos false α (by norm_num), h4]
  simp

/-- Outside the significance levels the quantile is `0`: two-sided at `α = 2`, the general
function is `2 - 2 Φ(0) = 1` at time `1`. -/
example : obrienFlemingSpendingFun false 2 1 = 1 := by
  have h0 : cdfQuantile (gaussianReal 0 1) 0 = 0 := by
    simp [cdfQuantile]
  rw [obrienFlemingSpendingFun_of_pos false 2 one_pos]
  norm_num [h0, cdf_gaussianReal_zero]

/-- The general function spends nothing before time `0`, at every level, even `α = 2`. -/
example : obrienFlemingSpendingFun true 2 (-1) = 0 :=
  obrienFlemingSpendingFun_of_nonpos true 2 (by norm_num)

end MathlibExtTest.Probability.Statistics.MultipleTesting.ObrienFlemingSpending
