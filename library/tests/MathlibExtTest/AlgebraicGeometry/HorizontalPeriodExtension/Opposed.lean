/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Opposed

/-! # Projection, rank, and graded action -/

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

example (p : ℤ) (x : E) :
    project H p z (project H p z x) = project H p z x :=
  project_fix H hz (project_mem H hz _ _)

example (p : ℤ) :
    Module.finrank ℂ (level H p z) = Module.finrank ℂ (level H p (z + 1)) :=
  level_rank H hz (by simpa) _

example (p : ℤ) (x : E) :
    diagonal H (fun i => (i : ℂ)) z (component H p z x) = (p : ℂ) • component H p z x :=
  diagonal_action H hz (component_mem H hz _ _) _

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
