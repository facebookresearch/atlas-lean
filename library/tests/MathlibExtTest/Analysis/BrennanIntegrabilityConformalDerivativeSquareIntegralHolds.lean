/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BrennanIntegrabilityConformalDerivativeSquareIntegralHolds

/-!
# Tests for the derivative-square area integral

These tests specialize
`MathlibExt.Analysis.BrennanIntegrabilityWanted.conformalDerivativeSquareIntegral_holds`
to an arbitrary conformal map onto the disk, and derive the corollary that the exponent `p = 2`
satisfies `UniversalIntegrability`, so `2 ≤ B_Bre`.
-/

namespace MathlibExtTest.Analysis.BrennanIntegrabilityConformalDerivativeSquareIntegralHolds

open MathlibExt.Analysis.BrennanIntegrabilityWanted
open scoped ENNReal

/-- Every conformal map onto the disk has derivative-square integral `pi`. -/
example (Omega : Set ℂ) (phi : ℂ → ℂ) (h : IsConformalEquivToUnitDisk Omega phi) :
    derivativePowerIntegral Omega phi 2 = ENNReal.ofReal Real.pi :=
  conformalDerivativeSquareIntegral_holds Omega phi h

/-- The exponent `2` is universally admissible. -/
theorem universalIntegrability_two : UniversalIntegrability 2 := fun Omega phi h => by
  unfold DerivativeIntegrable
  rw [conformalDerivativeSquareIntegral_holds Omega phi h]
  exact ENNReal.ofReal_lt_top

/-- Consequently Brennan's exponent is at least `2`. -/
example : (2 : EReal) ≤ B_Bre :=
  le_sSup ⟨2, universalIntegrability_two, rfl⟩

end MathlibExtTest.Analysis.BrennanIntegrabilityConformalDerivativeSquareIntegralHolds
