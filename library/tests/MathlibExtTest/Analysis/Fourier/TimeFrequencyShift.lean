/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.TimeFrequencyShift

open MeasureTheory TimeFrequency
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (volume : Measure Plane)

-- The phase is evaluated at the output point, not at the translated argument.
example (x ω : Plane) (f : Plane → ℂ) : shift x ω f x = phase ω x * f 0 := by
  rw [shift_apply, sub_self]

example (x t : Plane) (f : Plane → ℂ) : shift x 0 f t = f (t - x) := by
  rw [shift_apply, phase_zero, one_mul]

-- The essential-supremum norm case is included.
example (x ω : Plane) (f : Lp ℂ ∞ V) : ‖shiftLp x ω f‖ = ‖f‖ :=
  (shiftLp x ω).norm_map f

example (x ω : Plane) (f : Lp ℂ 2 V) :
    ⇑(ContinuousLinearMap.adjoint (shiftLp (p := 2) x ω : Lp ℂ 2 V →L[ℂ] Lp ℂ 2 V) f) =ᵐ[V]
      fun t ↦ modulation (-ω) f (t + x) := coe_shiftL2_adjoint x ω f

example (x ω : Plane) (g : SchwartzMap Plane ℂ) :
    ∃ f : SchwartzMap Plane ℂ, ∀ t, shift x ω f t = g t := by
  refine ⟨(shiftSchwartz x ω).symm g, fun t ↦ ?_⟩
  rw [← shiftSchwartz_apply, ContinuousLinearEquiv.apply_symm_apply]
