/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Splitting

/-! # Mixed derivatives of the period grading -/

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

example :
    db (dz (grading H)) z =
      dz (grading H) z * db (grading H) z - db (grading H) z * dz (grading H) z := by
  apply (horizontal_flat (W := grading H) _).1
  filter_upwards [Complex.continuous_im.continuousAt.eventually
    (lt_mem_nhds hz)] with t ht using grading_horizontal H ht

example (x : E) (p : ℤ) :
    dz (grading H) z (component H p z x) ∈ piece H (p - 1) z :=
  (grading_shift H hz (component_mem H hz p x)).1

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
