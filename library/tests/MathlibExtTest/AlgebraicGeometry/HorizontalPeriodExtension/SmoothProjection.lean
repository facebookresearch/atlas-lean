/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.SmoothProjection

/-! # Local sections and grading regularity -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} (hz : 0 < z.im)
include hz

example (p : ℤ) (x : E) : ∃ f : ℂ → E, f z = project H p z x ∧
    deriv f z ∈ level H (p - 1) z := by
  obtain ⟨s, hs, -, -, hd⟩ := level_section H hz (project_mem H hz p x)
  exact ⟨s, hs, hd⟩

example : DifferentiableAt ℝ (diagonal H (fun p => (p : ℂ))) z :=
  (diagonal_smooth H hz _).differentiableAt (by decide)

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
