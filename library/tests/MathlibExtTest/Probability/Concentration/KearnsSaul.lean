/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.KearnsSaul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the Kearns–Saul inequality -/

open MeasureTheory ProbabilityTheory Real MathlibExt.Probability.BernoulliSubGaussian
open scoped NNReal

-- A deterministic variable needs no variance allowance at either endpoint.
example : bernoulliVarianceProxy 0 = 0 ∧ bernoulliVarianceProxy 1 = 0 := by
  constructor <;> apply NNReal.eq <;> norm_num [bernoulliVarianceProxy, bernoulliProxy]

-- At the removable singularity the exponent is `t² / 8`, not zero.
example (t : ℝ) : (exp (t / 2) + exp (-(t / 2))) / 2 ≤ exp (t ^ 2 / 8) := by
  have h := kearnsSaul (p := 1 / 2) (by norm_num) t
  norm_num [bernoulliVarianceProxy, bernoulliProxy] at h
  convert h using 1 <;> ring_nf

-- The biased bound with the log odds evaluated explicitly.
example (t : ℝ) : exp (3 * t / 4) / 4 + 3 * exp (-t / 4) / 4 ≤ exp (t ^ 2 / (8 * log 3)) := by
  have h := kearnsSaul (p := 1 / 4) (by norm_num) t
  norm_num [bernoulliVarianceProxy, bernoulliProxy] at h
  convert h using 1 <;> ring_nf

-- Independently evaluate the MGF at the nonzero point of equality for `p = 1/4`.
example : mgf (fun x : ℝ ↦ x - 1 / 4) (bernoulliMeasure 1 0 ⟨1 / 4, by norm_num⟩) (2 * log 3) =
    exp (bernoulliVarianceProxy ⟨1 / 4, by norm_num⟩ * (2 * log 3) ^ 2 / 2) := by
  rw [mgf, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  have h3 := (log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have he : (bernoulliVarianceProxy ⟨1 / 4, by norm_num⟩ : ℝ) * (2 * log 3) ^ 2 / 2 =
      log 3 / 2 := by
    norm_num [bernoulliVarianceProxy, bernoulliProxy]
    field_simp
  rw [he, show 2 * log 3 * (1 - 1 / 4) = log 3 / 2 + log 3 by ring,
    show 2 * log 3 * (0 - 1 / 4) = log 3 / 2 - log 3 by ring, exp_add, exp_sub,
    exp_log (by norm_num : (0 : ℝ) < 3)]
  ring

-- For the opposite bias the log odds are negative. Use the bound as an expectation inequality.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (bernoulliMeasure 1 0 ⟨3 / 4, by norm_num⟩) μ) (t : ℝ) :
    (∫ ω, exp (t * (X ω - 3 / 4)) ∂μ) ≤ exp (t ^ 2 / (8 * log 3)) := by
  have h := (hX.hasSubgaussianMGF_bernoulli_iff.mpr le_rfl).mgf_le t
  norm_num [mgf, bernoulliVarianceProxy, bernoulliProxy] at h
  rw [one_div (3 : ℝ), log_inv] at h
  convert h using 1
  ring_nf

-- A smaller proxy fails for an actual fair Bernoulli measure.
example : ¬HasSubgaussianMGF (fun x : ℝ ↦ x - 1 / 2) (1 / 8)
    (bernoulliMeasure 1 0 ⟨1 / 2, by norm_num⟩) := by
  have h : HasLaw (id : ℝ → ℝ) (bernoulliMeasure 1 0 ⟨1 / 2, by norm_num⟩)
      (bernoulliMeasure 1 0 ⟨1 / 2, by norm_num⟩) := HasLaw.id
  intro hc
  have hle := NNReal.coe_le_coe.mpr (h.hasSubgaussianMGF_bernoulli_iff.mp hc)
  norm_num [bernoulliVarianceProxy, bernoulliProxy] at hle
