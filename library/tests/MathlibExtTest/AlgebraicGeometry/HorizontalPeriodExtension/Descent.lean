/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Descent

/-! # Independence of lift -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

example {b : ℕ} (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (p : ℤ)
    (z : ℂ) (n : ℤ) : untwisted H b p (z - n) = untwisted H b p z :=
  periodic_shift (untwisted_periodic H hT p) z n

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
