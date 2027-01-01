/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Polarization

/-! # Tests for the graded signs and orthogonality -/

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

example (x : E) (p : ℤ) : flatForm H (x - project H p z x) (project H p z x) = 0 :=
  flatForm_orthogonal H hz (residual_mem H hz _ _) (project_mem H hz _ _)

example (x : E) (hx : x ∈ piece H 1 z) (hne : x ≠ 0) : (flatForm H x x).re < 0 := by
  simpa using piece_positive H hz hx hne

example (x : E) (h : metricForm H z x x = 0) : x = 0 := by
  by_contra hn
  have hp := metricForm_pos H hz hn
  simp [h] at hp

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
