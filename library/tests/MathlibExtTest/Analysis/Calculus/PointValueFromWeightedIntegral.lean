/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.PointValueFromWeightedIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Tests for recovery of a point value from a weighted integral -/

open MeasureTheory Set WantedExt.Analysis.Calculus.PointValueFromWeightedIntegralWanted

-- The unit weight and the inclusion of the real line give a kernel with a unit jump.
example {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, ((if t ≤ x then t else t - 1 : ℝ) : ℂ)) = (x : ℂ) - 1 / 2 := by
  have hd : deriv Complex.ofReal = fun _ ↦ 1 := by
    funext t
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := t)).deriv
  have hlin : (∫ t in (0 : ℝ)..1, (t : ℂ)) = 1 / 2 := by
    rw [intervalIntegral.integral_ofReal (f := fun t ↦ t), integral_id]
    simp
  have h := sub_integral_mul_eq_integral_kernel_mul_deriv (w := fun _ ↦ 1) continuousOn_const
    (by simp [intervalIntegral.integral_const]) (u := Complex.ofReal)
    Complex.ofRealCLM.contDiff.contDiffOn hx
  simpa [intervalIntegral.integral_const, hd, hlin] using h.symm

-- At the left endpoint only the tail of the weight contributes, even for a signed weight.
example {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) (hw_int : ∫ t in (0 : ℝ)..1, w t = 1)
    {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Icc 0 1)) :
    u 0 - ∫ t in (0 : ℝ)..1, (w t : ℂ) * u t =
      ∫ t in (0 : ℝ)..1, -((∫ s in t..1, w s : ℝ) : ℂ) * deriv u t := by
  refine (sub_integral_mul_eq_integral_kernel_mul_deriv hw hw_int hu
    (left_mem_Icc.mpr zero_le_one)).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp [not_le.mpr ht.1]
