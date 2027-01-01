/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.DiskMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Metric MeasureTheory Real

example (R : ℝ) (hR : 0 ≤ R) :
    (∫ _z in closedBall (0 : ℂ) R, (1 : ℂ)) = (π * R ^ 2 : ℝ) • (1 : ℂ) := by
  rw [Complex.integral_closedBall_eq_circleAverage hR continuousOn_const]
  simp_rw [circleAverage_const]
  rw [intervalIntegral.integral_smul_const, integral_id, smul_smul]
  congr 1
  ring

example {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (h : deriv f 0 = 1)
    {R : ℝ} (hR : 0 ≤ R) (hR' : R < 1) :
    ∫ z in closedBall (0 : ℂ) R, deriv f z = (π * R ^ 2 : ℝ) • (1 : ℂ) := by
  simpa [MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted.taylorCoeff, h]
    using Complex.integral_deriv_mul_conj_pow hf hR hR' 0
