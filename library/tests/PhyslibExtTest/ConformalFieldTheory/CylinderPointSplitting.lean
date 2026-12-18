/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.ConformalFieldTheory.CylinderPointSplitting
import Mathlib.Tactic.NormNum

/-!
# Cylinder point-splitting conventions

The spatial-cylinder coordinate `z = exp(-i w)` corresponds to `a = -i`. The chiral
scalar vacuum correction is then positive, while the sum of the two chiral contributions to the
Hamiltonian density is negative. These examples check that convention and the dependence
on coordinate scale. They concern the formal current kernel specified by the library module.
-/

@[expose] public section

namespace PhyslibExtTest.ConformalFieldTheory.CylinderPointSplitting

open PowerSeries _root_.ConformalFieldTheory

example : (1 / 2 : ℂ) * constantCoeff (currentRegularPart (-Complex.I)) = 1 / 24 := by
  rw [half_constantCoeff_currentRegularPart]
  norm_num [neg_sq, Complex.I_sq]

example : -((1 / 2 : ℂ) * constantCoeff (currentRegularPart (-Complex.I)) +
    (1 / 2 : ℂ) * constantCoeff (currentRegularPart (-Complex.I))) = -1 / 12 := by
  rw [half_constantCoeff_currentRegularPart]
  norm_num [neg_sq, Complex.I_sq]

example : (1 / 2 : ℂ) * constantCoeff (currentRegularPart (-2 * Complex.I)) = 1 / 6 := by
  rw [half_constantCoeff_currentRegularPart]
  norm_num [mul_pow, Complex.I_sq]

-- Zero scale is a regular formal extension, not an invertible coordinate change.
example : cylinderCurrent 0 = 1 := by
  exact cylinderCurrent_zero

-- A vanishing linear coefficient forces the power-series inverse to be zero.
example : schwarzian ((X : PowerSeries ℂ) ^ 2) = 0 := by
  simp [schwarzian]

-- Translating the plane coordinate leaves the formal derivative expression unchanged.
example : schwarzian (exp ℂ) = schwarzian expMinusOne := by
  simp only [schwarzian, derivative_expMinusOne, derivative_exp]

-- The spatial-cylinder phase contributes a negative double-pole prefactor.
example : cylinderCurrent (-Complex.I) * (scaledExp (-Complex.I) - 1) ^ 2 =
    -(X ^ 2 : PowerSeries ℂ) * scaledExp (-Complex.I) := by
  have hscale : (C (-Complex.I) : PowerSeries ℂ) ^ 2 = -1 := by
    rw [← map_pow]
    simp only [neg_sq, Complex.I_sq, map_neg, map_one]
  simpa only [hscale, neg_one_mul] using
    cylinderCurrent_mul_scaledExp_sub_one_sq (-Complex.I)

-- Denominator clearing also accepts zero scale; the kernel value fixes its regular extension.
example : cylinderCurrent 0 = 1 ∧
    cylinderCurrent 0 * (scaledExp 0 - 1) ^ 2 = 0 := by
  constructor
  · exact cylinderCurrent_zero
  · rw [cylinderCurrent_mul_scaledExp_sub_one_sq]
    simp

-- The translated coordinate is based at zero and has a nonzero normalized derivative.
example : constantCoeff expMinusOne = 0 ∧
    coeff 0 (derivative expMinusOne) = 1 ∧
    coeff 0 (derivative expMinusOne) ≠ 0 := by
  have hderiv : coeff 0 (derivative expMinusOne) = 1 := by
    rw [coeff_derivative]
    simpa only [Nat.zero_add, Nat.cast_zero, zero_add, mul_one] using coeff_one_expMinusOne
  refine ⟨constantCoeff_expMinusOne, hderiv, ?_⟩
  rw [hderiv]
  exact one_ne_zero

#print axioms ConformalFieldTheory.cylinderCurrent_coeff_two
#print axioms ConformalFieldTheory.currentRegularPart_constantCoeff
#print axioms ConformalFieldTheory.schwarzian
#print axioms ConformalFieldTheory.cylinderCurrent_mul_denominator
#print axioms ConformalFieldTheory.cylinderCurrent_mul_scaledExp_sub_one_sq
#print axioms ConformalFieldTheory.cylinderCurrent_zero
#print axioms ConformalFieldTheory.cylinderCurrent_eq
#print axioms ConformalFieldTheory.half_constantCoeff_currentRegularPart
#print axioms ConformalFieldTheory.schwarzian_expMinusOne
#print axioms ConformalFieldTheory.constantCoeff_expMinusOne
#print axioms ConformalFieldTheory.coeff_one_expMinusOne
#print axioms ConformalFieldTheory.half_constantCoeff_currentRegularPart_eq_schwarzian

end PhyslibExtTest.ConformalFieldTheory.CylinderPointSplitting
