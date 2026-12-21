/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Moments.StrictJensenMGF
import MathlibExt.Probability.Distributions.Uniform
import MathlibExt.Probability.Distributions.UniformMGF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for the strict Jensen inequality for the moment-generating function

* A variable uniform on `[-1, 1]` has mean `0` and is not almost surely constant, so its
  moment-generating function exceeds `1` at every `t ≠ 0`, and so does the expectation of
  `exp (t X)` in `[0, ∞]`.
* The hypothesis that `X` is not almost surely constant cannot be dropped: for a constant
  variable the two sides are equal.
-/

open MeasureTheory ProbabilityTheory Set Real
open MeasureTheory.pdf

namespace MathlibExtTest.Probability.Moments.StrictJensenMGF

private theorem law : IsUniform (id : ℝ → ℝ) (Icc (-1) 1) (volume[|Icc (-1) 1]) :=
  IsUniform.cond

private instance : IsProbabilityMeasure (volume[|Icc (-1 : ℝ) 1]) :=
  law.isProbabilityMeasure (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])

private theorem integrable_id : Integrable (id : ℝ → ℝ) (volume[|Icc (-1 : ℝ) 1]) := by
  have h : IntegrableOn (fun x : ℝ ↦ x) (Icc (-1) 1) := continuous_id.integrableOn_Icc
  exact h.smul_measure (by simp [Real.volume_Icc])

private theorem mean_zero : ∫ x, x ∂volume[|Icc (-1 : ℝ) 1] = 0 := by
  have h := IsUniform.integral_of_Icc (by norm_num) law
  norm_num at h ⊢
  exact h

private theorem not_const : ¬∃ c, (id : ℝ → ℝ) =ᵐ[volume[|Icc (-1 : ℝ) 1]] fun _ => c := by
  rintro ⟨c, hc⟩
  have hvar : Var[id; volume[|Icc (-1 : ℝ) 1]] = 0 := by
    rw [variance_congr hc]
    have h0 := variance_const_add (μ := volume[|Icc (-1 : ℝ) 1])
      (aestronglyMeasurable_const (b := (0 : ℝ))) c
    simp only [add_zero] at h0
    rw [h0]
    exact variance_zero _
  have h := IsUniform.variance_of_Icc (by norm_num) law
  rw [hvar] at h
  norm_num at h

example {t : ℝ} (ht : t ≠ 0) :
    1 < ∫⁻ x, ENNReal.ofReal (exp (t * id x)) ∂volume[|Icc (-1 : ℝ) 1] := by
  simpa [mean_zero] using ofReal_exp_mul_integral_lt_lintegral ht integrable_id not_const

example {t : ℝ} (ht : t ≠ 0) : 1 < sinh t / t := by
  have hexp : Integrable (fun x ↦ exp (t * id x)) (volume[|Icc (-1 : ℝ) 1]) := by
    have h : IntegrableOn (fun x : ℝ ↦ exp (t * x)) (Icc (-1) 1) :=
      (by fun_prop : Continuous fun x : ℝ ↦ exp (t * x)).integrableOn_Icc
    exact h.smul_measure (by simp [Real.volume_Icc])
  have h := exp_mul_integral_lt_mgf ht integrable_id hexp not_const
  simp only [id] at h
  rwa [mean_zero, mul_zero, exp_zero, IsUniform.mgf_of_Icc_neg_one_one law ht] at h

example (c t : ℝ) :
    exp (t * ∫ _ : ℝ, c ∂volume[|Icc (-1 : ℝ) 1]) =
      mgf (fun _ : ℝ ↦ c) (volume[|Icc (-1) 1]) t := by
  simp [mgf]

end MathlibExtTest.Probability.Moments.StrictJensenMGF
