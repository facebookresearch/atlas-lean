/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.FinalSizeDistributedResistance

/-! Tests for the final size curve: the force response of the exponential resistance
density, its value and that of its derivative at the origin, and the final-size relation at
no initial dose. -/

open Set

namespace DomainsTest.Biology.Epidemiology.FinalSizeDistributedResistance

open Domains.Biology.Epidemiology.FinalSizeDistributedResistance
open WantedExt.Biology.KermackMcKendrickDoseThresholdWanted (doseResponse)

/-- The exponential resistance density `σ(m) = exp (-m)` on the nonnegative half-line. -/
noncomputable def expDensity (m : ℝ) : ℝ := Real.exp (-m)

/-- It is positive. -/
theorem expDensity_pos (m : ℝ) : 0 < expDensity m := Real.exp_pos _

/-- The force response vanishes at the origin, for every density. -/
theorem forceResponse_zero_expDensity (R : ℝ) : forceResponse R expDensity 0 = 0 :=
  forceResponse_zero R expDensity

/-- So does its derivative. -/
theorem forceResponseDeriv_zero_expDensity (R : ℝ) :
    forceResponseDeriv R expDensity 0 = 0 :=
  forceResponseDeriv_zero R expDensity

/-- Both are nonnegative for a nonnegative reproduction number. -/
theorem nonneg_expDensity {R y : ℝ} (hR : 0 ≤ R) (hy : 0 ≤ y) :
    0 ≤ forceResponse R expDensity y ∧ 0 ≤ forceResponseDeriv R expDensity y :=
  ⟨forceResponse_nonneg hR hy fun m _ => (expDensity_pos m).le,
    forceResponseDeriv_nonneg hR hy fun m _ => (expDensity_pos m).le⟩

/-- For the exponential density the derivative expression is
`R * y * exp (-y)`: the convolution of `exp (-m)` with `exp (m - y)` over `[0, y]`. -/
theorem forceResponseDeriv_expDensity (R y : ℝ) :
    forceResponseDeriv R expDensity y = R * (y * Real.exp (-y)) := by
  have h : ∀ m : ℝ, expDensity m * Real.exp (m - y) = Real.exp (-y) := by
    intro m
    rw [expDensity, ← Real.exp_add]
    ring_nf
  simp only [forceResponseDeriv, h, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- The dose response is nonnegative on the nonnegative half-line and vanishes at `0`. -/
theorem doseResponse_values : doseResponse 0 = 0 ∧ 0 ≤ doseResponse 1 := by
  refine ⟨by simp [doseResponse], doseResponse_nonneg (by norm_num)⟩

/-- No initial dose gives no epidemic. -/
theorem isFinalSize_zero (R : ℝ) : IsFinalSize R expDensity 0 0 :=
  isFinalSize_zero_zero R expDensity

end DomainsTest.Biology.Epidemiology.FinalSizeDistributedResistance
