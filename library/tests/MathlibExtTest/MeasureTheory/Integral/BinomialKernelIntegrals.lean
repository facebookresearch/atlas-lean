/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.BinomialKernelIntegrals

open Set Filter MeasureTheory Real
open scoped Topology

-- Both kernels see the negative right limit even if the test is zero at the endpoint.
example :
    let g := (Ioi (0 : ℝ)).indicator (fun _ ↦ (-2 : ℝ))
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..n, ((1 + x / n) ^ n)⁻¹ * g (x / n)) atTop (𝓝 (-2)) ∧
      Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..n, (1 - x / n) ^ n * g (x / n)) atTop (𝓝 (-2)) := by
  dsimp only
  apply binomial_kernel_integrals_tendsto_right_limit
    (measurable_const.indicator measurableSet_Ioi) (M := 2)
  · intro y hy
    rw [indicator_of_mem (s := Ioi (0 : ℝ)) hy.1]
    norm_num
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (indicator_of_mem (s := Ioi (0 : ℝ)) hy (fun _ ↦ (-2 : ℝ))).symm

-- The reciprocal-weight conclusion is unchanged in the quotient form of the integral.
example : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..n,
    log (2 + cos (x / n)) / (1 + x / n) ^ n) atTop (𝓝 (log 3)) := by
  simpa only [div_eq_mul_inv, mul_comm] using binomial_kernel_integrals_log_two_add_cos.1

-- The subtractive-weight conclusion also holds on the half-open integration interval.
example : Tendsto (fun n : ℕ ↦ ∫ x in Ioc (0 : ℝ) n,
    (1 - x / n) ^ n * log (2 + cos (x / n))) atTop (𝓝 (log 3)) := by
  simpa only [intervalIntegral.integral_of_le (Nat.cast_nonneg _)] using
    binomial_kernel_integrals_log_two_add_cos.2
