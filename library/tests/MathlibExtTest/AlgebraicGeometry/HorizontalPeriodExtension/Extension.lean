/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Extension

/-! # The value of the extended filtration at zero and on the cover -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

example (b : ℕ) (hb : 0 < b) (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) :
    ∃ F : ℂ → ℤ → Submodule ℂ C.complexSpace,
      HolomorphicFiltrationOn C e F {t : ℂ | ‖t‖ < 1} ∧ Antitone (F 0) ∧
        ∀ z, 0 < z.im → ∀ p,
          F (Complex.exp (2 * Real.pi * Complex.I * z)) p =
            (H.F z p).map (truncatedExp C (truncatedComplexLog C e H b) b (-z)) := by
  obtain ⟨U⟩ :=
    WantedExt.AlgebraicGeometry.LimitingHodgeStructuresWanted.unipotent_period_extension
      V C r e w H b hb hT
  exact ⟨U.F, U.holomorphic, U.limit_filtration, U.normalized⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
