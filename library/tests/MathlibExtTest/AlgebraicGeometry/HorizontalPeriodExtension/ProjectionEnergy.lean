/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.ProjectionEnergy

/-! # Sign of the projection trace -/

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

example (p : ℤ) :
    (opTrace (db (project H p) z * dz (project H p) z)).re ≤ 0 :=
  (project_energy H hz p).2

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
