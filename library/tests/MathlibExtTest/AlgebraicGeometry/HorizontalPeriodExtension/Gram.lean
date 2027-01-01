/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Gram

/-! # Flat determinant on an orthonormal frame -/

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

example (p : ℤ) : ∃ u : Fin (Module.finrank ℂ (level H p z)) → E,
    IsFrame (level H p z) u ∧ ‖(gram H u).det‖ = 1 := by
  obtain ⟨u, hu, hl⟩ := level_orthonormal H hz (p := p) rfl
  exact ⟨u, hu, gram_unit H hz hu hl⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
