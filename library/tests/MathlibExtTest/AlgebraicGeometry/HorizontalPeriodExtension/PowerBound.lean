/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.PowerBound

/-! # Uniform height normalization of a single minor -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

example {b k : ℕ} {p : ℤ} (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (hk : Module.finrank ℂ (level H p Complex.I) = k) (l : Fin k → E →L[ℂ] ℂ) :
    ∃ (D : ℝ) (n : ℕ), 0 < D ∧ 0 < n ∧ StripWeight (weight H b p l D n) := by
  obtain ⟨D, n, hd, hn, h⟩ := simultaneous_weights H hT hk l
  exact ⟨D, n, hd, hn, h id⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
