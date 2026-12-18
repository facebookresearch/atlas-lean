/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.RationalExponentialAverage
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory Filter Real
open scoped Topology

-- At rate four the integral lies between 3/4 and 7/8, not merely between zero and one.
example : (∫ x in Ioi (0 : ℝ), 4 * exp (-(4 * x)) * ((x ^ 2 + 1) / (x ^ 2 + x + 1))) ∈
    Icc (3 / 4) (7 / 8) := by
  obtain ⟨_, hl, hu⟩ := rational_exponential_average_bounds (t := 4) (by norm_num)
  norm_num at hl hu
  constructor <;> linarith

-- Integrability is not restricted to the integer sampling rates in the limit theorem.
example : IntegrableOn (fun x : ℝ ↦ (1 / 2) * exp (-(1 / 2 * x)) *
    ((x ^ 2 + 1) / (x ^ 2 + x + 1))) (Ioi 0) :=
  (rational_exponential_average_bounds (t := 1 / 2) (by norm_num)).1

-- Including zero in the integration domain gives the same limit.
example : Tendsto (fun n : ℕ ↦ ∫ x in Ici (0 : ℝ), (n : ℝ) * exp (-((n : ℝ) * x)) *
    ((x ^ 2 + 1) / (x ^ 2 + x + 1))) atTop (𝓝 1) := by
  simpa only [integral_Ici_eq_integral_Ioi] using tendsto_rational_exponential_average
