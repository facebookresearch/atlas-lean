/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Minors

/-! # Nonvanishing for a dual family -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

example {b k : ℕ} {s : Fin k → E} {l : Fin k → E →L[ℂ] ℂ} (z : ℂ)
    (hl : IsDual (fun i => flow H b (-z) (s i)) l) : minor H b z s l = 1 := by
  rw [minor, isDual_iff_samples.mp hl, Matrix.det_one]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
