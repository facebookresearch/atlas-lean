/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.RealLUnique

/-!
# Tests for `MathlibExt.NumberTheory.ModularForms.ModularPolynomial.RealLUnique`
-/

set_option autoImplicit false

@[expose] public section

#check @LaurentSeries.ConvergesOnPuncturedUnitDisc.hasSum_mul
#check @LaurentSeries.ConvergesOnPuncturedUnitDisc.tsum_mul_tsum
#check @LaurentSeries.ConvergesOnPuncturedUnitDisc.mul
#check @LaurentSeries.ConvergesOnPuncturedUnitDisc.realL
#check @ModularCurve.RealL.convergesOnPuncturedUnitDisc
#check @ModularCurve.RealL.unique

#print axioms LaurentSeries.ConvergesOnPuncturedUnitDisc.hasSum_mul
#print axioms LaurentSeries.ConvergesOnPuncturedUnitDisc.tsum_mul_tsum
#print axioms LaurentSeries.ConvergesOnPuncturedUnitDisc.mul
#print axioms LaurentSeries.ConvergesOnPuncturedUnitDisc.realL
#print axioms ModularCurve.RealL.convergesOnPuncturedUnitDisc
#print axioms ModularCurve.RealL.unique

/-- The product of the monomials `w⁻¹` and `2 w³` is the sum of the product series. -/
example {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    w ^ (-1 : ℤ) * (2 * w ^ (3 : ℤ)) = ∑' n : ℤ,
      (HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.single (3 : ℤ) (2 : ℂ) :
        LaurentSeries ℂ).coeff n * w ^ n := by
  rw [← (LaurentSeries.convergesOnPuncturedUnitDisc_single (-1) (1 : ℂ)).tsum_mul_tsum
      (LaurentSeries.convergesOnPuncturedUnitDisc_single 3 (2 : ℂ)) hw0 hw1,
    LaurentSeries.tsum_coeff_single_mul_zpow, LaurentSeries.tsum_coeff_single_mul_zpow, one_mul]

/-- A Laurent series realizing the zero function on `ℍ` in `q = e^{2πiτ}` is zero. -/
example (A : LaurentSeries ℂ) (hA : ModularCurve.RealL 1 A 0) : A = 0 :=
  hA.unique one_pos (ModularCurve.RealL.zero 1)
