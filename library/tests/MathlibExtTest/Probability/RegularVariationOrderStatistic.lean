/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RegularVariationOrderStatistic
import Mathlib.Tactic.Linarith

/-! # Tests for localization of intermediate upper order statistics -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open MathlibExt.Probability.Statistics.Measurement
open MathlibExt.Probability.RegularVariation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) (hac : μ ≪ volume)
    (htail : ∀ x, cdf μ x < 1) {α : ℝ} (hα : 0 < α)
    (hRV : IsRegularlyVarying (fun x ↦ 1 - cdf μ x) (-α))
    {k : ℕ → ℕ} (hk : ∀ n ≥ 2, 1 ≤ k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hk_zero : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))

include hindep hlaw hac htail hα hRV hk hk_top hk_zero

-- Direct specialization when the cdf has derivative f at every point.
example {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt (cdf μ) (f x) x)
    (hvonMises : Tendsto (fun x ↦ x * f x / (1 - cdf μ x)) atTop (𝓝 α)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P {ω | ∃ h : k n < n,
      |orderStatistic (fun i : Fin n ↦ Y i ω) (Fin.rev ⟨k n, h⟩) /
        cdfQuantile μ (1 - 1 / ((n : ℝ) / k n)) - 1| < ε}) atTop (𝓝 1) :=
  tendsto_measure_abs_orderStatistic_div_cdfQuantile_sub_one_lt hindep hlaw hac
    (Eventually.of_forall hf) htail hα hRV hvonMises hk hk_top hk_zero

-- At radius one the open band excludes a zero ratio, even with totalized division.
example (hf : ∀ᶠ x in atTop, DifferentiableAt ℝ (cdf μ) x)
    (hvonMises : Tendsto (fun x ↦ x * deriv (cdf μ) x / (1 - cdf μ x)) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ h : k n < n,
      0 < orderStatistic (fun i : Fin n ↦ Y i ω) (Fin.rev ⟨k n, h⟩) /
        cdfQuantile μ (1 - (k n : ℝ) / n)}) atTop (𝓝 1) := by
  have hband := tendsto_measure_abs_orderStatistic_div_cdfQuantile_sub_one_lt hindep hlaw hac
    (hf.mono fun _ hd ↦ hd.hasDerivAt) htail hα hRV hvonMises hk hk_top hk_zero 1 one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hband tendsto_const_nhds ?_ (fun _ ↦ prob_le_one)
  intro n
  apply measure_mono
  rintro ω ⟨h, hω⟩
  rw [one_div_div] at hω
  exact ⟨h, by linarith only [(abs_lt.mp hω).1]⟩
