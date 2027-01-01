/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Adjoints

/-! # Self-adjointness and the sign on the lowering operator -/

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

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I

example (x : E) :
    star (metricForm H z x (grading H z x)) = metricForm H z x (grading H z x) := by
  rw [metricForm_star H hz, metric_grading H hz]

example (x : E) :
    metricForm H z (dz (grading H) z x) (dz (grading H) z x) =
      -metricForm H z x (db (grading H) z (dz (grading H) z x)) :=
  (metric_derivatives H hz x _).1

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
