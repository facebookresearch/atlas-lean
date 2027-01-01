/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DelayedConversions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for delayed conversions

* For exponential delays of rate $\lambda = 1/W$, the recorded rate is $p/e$, and
  $0.36 p < p/e < 0.37 p$ for $p > 0$.
* A campaign that converts $1/10$ of its clicks, with delays of rate $1/10$ per day, has a smaller
  recorded rate than a campaign that converts $6/100$, with delays of rate $1$ per day, for ages
  uniform on $[0, 7]$ days: below $0.042$ against above $0.051$.

Each example assumes, for each campaign, measurable maps on a probability space: a conversion
indicator with the stated probability, a delay independent of it with the exponential law of the
stated rate, and an age independent of the pair, uniform on $[0, W]$; the first example also
assumes $p > 0$ and $W > 0$. Every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.DelayedConversions

open MeasureTheory ProbabilityTheory Set Cslib.MachineLearning.DelayedConversions

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Ω → Bool} {D E : Ω → ℝ} (hC : Measurable C) (hD : Measurable D) (hE : Measurable E)
    (hind : IndepFun C D μ) (hindE : IndepFun (fun ω => (C ω, D ω)) E μ) {p W : ℝ} (hp0 : 0 < p)
    (hp : μ.real {ω | C ω = true} = p) (hW : 0 < W) (hlaw : HasLaw D (expMeasure W⁻¹) μ)
    (hU : pdf.IsUniform E (Icc 0 W) μ) :
    μ.real {ω | C ω = true ∧ D ω ≤ E ω} = p * Real.exp (-1) ∧
    0.36 * p < p * Real.exp (-1) ∧ p * Real.exp (-1) < 0.37 * p := by
  have h := recorded_rate_uniform_age hC hD hE hind hindE hp (inv_pos.2 hW) hW hlaw hU
  rw [inv_mul_cancel₀ hW.ne'] at h
  have he := Real.exp_one_gt_d9
  have he' := Real.exp_one_lt_d9
  have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  refine ⟨by rw [h]; ring, ?_, ?_⟩
  · rw [hinv]
    have : (0.36 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      linarith
    nlinarith
  · rw [hinv]
    have : (Real.exp 1)⁻¹ < 0.37 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    nlinarith

example {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁}
    {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {C₁ : Ω₁ → Bool} {D₁ E₁ : Ω₁ → ℝ} (hC₁ : Measurable C₁) (hD₁ : Measurable D₁)
    (hE₁ : Measurable E₁) (hind₁ : IndepFun C₁ D₁ μ₁)
    (hindE₁ : IndepFun (fun ω => (C₁ ω, D₁ ω)) E₁ μ₁) (hp₁ : μ₁.real {ω | C₁ ω = true} = 1 / 10)
    (hlaw₁ : HasLaw D₁ (expMeasure (1 / 10)) μ₁) (hU₁ : pdf.IsUniform E₁ (Icc 0 7) μ₁)
    {C₂ : Ω₂ → Bool} {D₂ E₂ : Ω₂ → ℝ} (hC₂ : Measurable C₂) (hD₂ : Measurable D₂)
    (hE₂ : Measurable E₂) (hind₂ : IndepFun C₂ D₂ μ₂)
    (hindE₂ : IndepFun (fun ω => (C₂ ω, D₂ ω)) E₂ μ₂) (hp₂ : μ₂.real {ω | C₂ ω = true} = 6 / 100)
    (hlaw₂ : HasLaw D₂ (expMeasure 1) μ₂) (hU₂ : pdf.IsUniform E₂ (Icc 0 7) μ₂) :
    μ₁.real {ω | C₁ ω = true ∧ D₁ ω ≤ E₁ ω} < 0.042 ∧
    0.051 < μ₂.real {ω | C₂ ω = true ∧ D₂ ω ≤ E₂ ω} := by
  rw [recorded_rate_uniform_age hC₁ hD₁ hE₁ hind₁ hindE₁ hp₁ (by norm_num) (by norm_num) hlaw₁ hU₁,
    recorded_rate_uniform_age hC₂ hD₂ hE₂ hind₂ hindE₂ hp₂ (by norm_num) (by norm_num) hlaw₂ hU₂]
  refine ⟨?_, ?_⟩
  · -- `e^{7/10} ≥ 1 + 7/10`, so `e^{-7/10} ≤ 10/17`
    have h1 := Real.add_one_le_exp (7 / 10 : ℝ)
    have h2 : Real.exp (-(1 / 10 * 7)) ≤ 10 / 17 := by
      rw [show -(1 / 10 * 7 : ℝ) = -(7 / 10) by norm_num, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    norm_num
    linarith
  · have h3 := Real.exp_pos (-7 : ℝ)
    norm_num
    linarith

end CSLibExtTest.MachineLearning.DelayedConversions
