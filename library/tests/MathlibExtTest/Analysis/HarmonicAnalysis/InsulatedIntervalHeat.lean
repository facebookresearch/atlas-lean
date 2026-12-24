/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HarmonicAnalysis.InsulatedIntervalHeat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the cosine-series temperature field

The field with hypotheses has the value of the field for all parameters. For `L = 0` the field is
`0`. On `[0, π]` the constant profile `1` has the cosine coefficients `a₀ = 2` and `aₙ = 0` for
`n ≥ 1`, so its field is `1` everywhere.
-/

namespace MathlibExtTest.Analysis.HarmonicAnalysis.InsulatedIntervalHeat

open Filter WantedExt.Analysis.HarmonicAnalysis.InsulatedIntervalHeatWanted

-- The field with hypotheses has the value of the field for all parameters.
example (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) (f : ℝ → ℝ)
    (hf : ∀ n : ℕ, IntervalIntegrable (fun s => f s * Real.cos (n * Real.pi / L * s))
      MeasureTheory.volume 0 L) :
    (cosineSeriesTemperatureField L κ hL hκ f hf).1 = (cosineSeriesTemperature L κ f).1 :=
  rfl

-- For `L = 0` the field is `0`.
example (κ : ℝ) (f : ℝ → ℝ) (x t : ℝ) : (cosineSeriesTemperature 0 κ f).1 x t = 0 := by
  rw [(cosineSeriesTemperature 0 κ f).2 x t]
  simp only [div_zero, zero_mul, zero_div, Finset.sum_const_zero, add_zero]
  exact tendsto_const_nhds.limUnder_eq

-- On `[0, π]` the constant profile `1` has the field `1` everywhere.
example (κ x t : ℝ) : (cosineSeriesTemperature Real.pi κ fun _ => 1).1 x t = 1 := by
  have hq (n : ℕ) : (n : ℝ) * Real.pi / Real.pi = n := mul_div_cancel_right₀ _ Real.pi_ne_zero
  have hcoef (n : ℕ) (hn : n ≠ 0) : ∫ s in (0 : ℝ)..Real.pi, Real.cos (n * s) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos (Nat.cast_ne_zero.mpr hn), integral_cos]
    simp [Real.sin_nat_mul_pi]
  rw [(cosineSeriesTemperature Real.pi κ fun _ => 1).2 x t]
  refine (tendsto_const_nhds.congr fun N => ?_).limUnder_eq
  simp only [one_mul, hq]
  rw [Finset.sum_eq_zero fun n hn => by rw [hcoef n (by simp at hn; omega)]; ring]
  simp [Real.pi_ne_zero]

end MathlibExtTest.Analysis.HarmonicAnalysis.InsulatedIntervalHeat
