/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SourceGaussianPenaltyConverse
import MathlibExt.InformationTheory.ScalarGaussianKL
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

-- A shifted normal has variance one but second moment two. Relative to N(0,2),
-- its KL is log(2)/2, NOT zero. After paying that penalty, MSE ≤ 1/4 still
-- forces at least one bit of information for every joint reconstruction law.
example (P : ProbabilityMeasure (ℝ × ℝ))
    (hsrc : (P : Measure (ℝ × ℝ)).map Prod.snd = gaussianReal 1 1)
    (he : Integrable (fun z : ℝ × ℝ => (z.2-z.1) ^ 2) (P : Measure (ℝ × ℝ)))
    (hbudget : (∫ z : ℝ × ℝ, (z.2-z.1) ^ 2 ∂(P : Measure (ℝ × ℝ))) ≤ 1 / 4) :
    1 ≤ measureMutualInformation P := by
  have hsq : Integrable (fun x : ℝ => x ^ 2)
      ((P : Measure (ℝ × ℝ)).map Prod.snd) := by
    rw [hsrc]
    exact (memLp_id_gaussianReal (μ := 1) (v := 1) 2).integrable_sq
  have hx : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) (P : Measure (ℝ × ℝ)) :=
    hsq.comp_measurable measurable_snd
  have hm : (∫ x : ℝ, x ^ 2 ∂gaussianReal 1 1) = 2 := by
    have h := variance_id_gaussianReal (μ := 1) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal (μ := 1) (v := 1) 2)] at h
    simp only [integral_id_gaussianReal, Pi.pow_apply, id_eq, NNReal.coe_one, one_pow] at h
    linarith
  have hxv : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂(P : Measure (ℝ × ℝ))) = 2 := by
    rw [← hm, ← hsrc, integral_map measurable_snd.aemeasurable (by fun_prop)]
  have hd : (0 : ℝ) < ((1 / 4 : ℝ≥0) : ℝ) := by norm_num
  have h := (source_gaussian_penalty_converse P 2 (1 / 4) (by norm_num) hd hx
    (by simpa using hxv) he).2 (by simpa using hbudget)
  have hkl : klDiv (gaussianReal 1 1) (gaussianReal 0 2) =
      ENNReal.ofReal (Real.log 2 / 2) := by
    rw [MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal
      1 0 1 2 (by norm_num) (by norm_num)]
    congr 1
    norm_num [MathlibExt.InformationTheory.ScalarGaussianKL.scalarGaussianKLReal]
  have hlog : Real.log ((2 : ℝ) / ((1 / 4 : ℝ≥0) : ℝ)) / 2 =
      Real.log 2 + Real.log 2 / 2 := by
    rw [show (2 : ℝ) / ((1 / 4 : ℝ≥0) : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    ring
  have hp : 0 < Real.log 2 := Real.log_pos one_lt_two
  change ENNReal.ofReal (max 0 (Real.log ((2 : ℝ) / ((1 / 4 : ℝ≥0) : ℝ)) / 2)) ≤
    ENNReal.ofReal (Real.log 2) * measureMutualInformation P +
      klDiv ((P : Measure (ℝ × ℝ)).map Prod.snd) (gaussianReal 0 2) at h
  rw [hsrc, hkl, hlog, max_eq_right (by linarith),
    ENNReal.ofReal_add hp.le (by positivity)] at h
  have h' := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h
  have hc : ENNReal.ofReal (Real.log 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  apply (ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top).mp
  simpa [mul_comm] using h'
