/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.AtlanticOverturningFreshwaterTransport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checks for Atlantic overturning freshwater transport

A uniform salinity profile gives zero for any balanced flow. For a linear profile across
a reversing flow, slopes 1 and −1 give −2/105 and 2/105 respectively.
-/

open EarthScience MeasureTheory

example (bottom top s : ℝ) (v : ℝ → ℝ) (h : bottom ≤ top)
    (hv : IntervalIntegrable v volume bottom top) (hzero : (∫ z in bottom..top, v z) = 0) :
    atlanticOverturningFreshwaterTransport bottom top v (fun _ => s) h hv
      (hv.mul_const s) hzero = 0 := by
  rw [atlanticOverturningFreshwaterTransport, intervalIntegral.integral_mul_const, hzero,
    zero_mul, mul_zero]

example (k : ℝ) :
    atlanticOverturningFreshwaterTransport (-1) 1 (fun z => z) (fun z => 36 + k * z)
      (by norm_num) (continuous_id.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (by rw [integral_id]; norm_num) =
      -(2 * k) / 105 := by
  have h₁ : IntervalIntegrable (fun z : ℝ => 36 * z) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₂ : IntervalIntegrable (fun z : ℝ => k * z ^ 2) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h : (fun z : ℝ => z * (36 + k * z)) = fun z => 36 * z + k * z ^ 2 := by
    funext z
    ring
  simp only [atlanticOverturningFreshwaterTransport]
  rw [h, intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  ring
