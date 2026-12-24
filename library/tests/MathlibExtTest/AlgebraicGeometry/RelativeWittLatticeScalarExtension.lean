/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeWittLatticeMatrixAction
import MathlibExt.AlgebraicGeometry.RelativeWittLatticeScalarExtension
import MathlibExt.AlgebraicGeometry.RelativeWittUnramifiedNormalization
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# The doubled rank-one lattice under the diagonal of the binary field

Along the diagonal `𝔽₂ → 𝔽₂ × 𝔽₂`, the image of twice the standard lattice is twice the target
standard lattice. With coefficients `W(𝔽_2)` and uniformizer `2`, the image has bound one but
does not contain the constant vector one.
-/

noncomputable section

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.AlgebraicGeometry.RelativeWittUnramifiedNormalization (integralEquiv)
open MathlibExt.LinearAlgebra.LocalizedLattices (lower IsBoundedBy)
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

private abbrev k := ZMod 2
private abbrev W := WittVector 2 k

private def coeffs : CoefficientData 2 k W 2 where
  complete := WittVector.isAdicCompleteIdealSpanP (p := 2) (k := k)
  perfect := PerfectRing.bijective_frobenius
  uniformizer_nonzero := (WittVector.irreducible 2).ne_zero
  maximal := (WittVector.irreducible 2).maximalIdeal_eq
  residue := (Ideal.quotEquivOfEq (WittVector.irreducible 2).maximalIdeal_eq).trans
    WittVector.quotientPEquiv
  residue_normalized := by ext x; rfl
  ramification := 1
  ramification_positive := Nat.zero_lt_one
  ramification_ideal := (pow_one _).symm

private def src : PerfectAlgebra 2 k :=
  ⟨CommAlgCat.of k k, by decide, PerfectRing.bijective_frobenius⟩

private def dst : PerfectAlgebra 2 k :=
  ⟨CommAlgCat.of k (k × k), by decide, PerfectRing.bijective_frobenius (R := k × k)⟩

private def diag : src ⟶ dst := ObjectProperty.homMk (CommAlgCat.ofHom (Algebra.ofId k (k × k)))

private abbrev extension := latticeScalarExtension 2 k W 2 1 coeffs
private abbrev action := latticeMatrixAction 2 k W 2 1 extension coeffs
private abbrev two (R : PerfectAlgebra 2 k) := parameter 2 k W 2 R
private def unitTwo (R : PerfectAlgebra 2 k) : (Rational 2 k W 2 R)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Rational 2 k W 2 R) (two R)).unit

private def doubled (R : PerfectAlgebra 2 k) :=
  action.act R (Matrix.GeneralLinearGroup.scalar (Fin 1) (unitTwo R)) (action.standard R)

private theorem doubled_module (R : PerfectAlgebra 2 k) :
    (doubled R).module = lower _ (two R) 1 1 := by
  rw [doubled, action.image, matrixImage, action.standard_image, lower, pow_one]
  congr 1
  apply LinearMap.ext
  intro v
  change (Matrix.GeneralLinearGroup.scalar (Fin 1) (unitTwo R)).val.mulVec v = _
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_const_mulVec]
  exact congrArg (fun z : Rational 2 k W 2 R ↦ z • v) (IsUnit.unit_spec _)

-- Along the diagonal the output is precisely twice the whole target integral module.
private theorem diagonal_image :
    (extension.map diag (doubled src)).module = lower _ (two dst) 1 1 := by
  have hu : Units.map (rationalMap 2 k W 2 diag) (unitTwo src) = unitTwo dst := by
    apply Units.ext
    change rationalMap 2 k W 2 diag (↑(unitTwo src)) = ↑(unitTwo dst)
    simp only [unitTwo, IsUnit.unit_spec, rationalMap_unit, two, parameter, integralMap_coefficient]
  rw [doubled, action.naturality, action.standard_naturality,
    Matrix.GeneralLinearGroup.map_scalar, hu]
  exact doubled_module dst

-- The same bound one works after extending scalars; no larger exponent is needed.
example : IsBoundedBy _ _ _
    (extension.map diag (doubled src)) 1 := by
  apply extension.bounded
  have hstd := extension.increasing src (action.standard src) (Nat.zero_le 1)
    (by simp [IsBoundedBy, action.standard_image])
  rw [IsBoundedBy, doubled_module]
  exact ⟨le_rfl, hstd.1.trans hstd.2⟩

-- In particular the image is not the standard lattice: it does not contain the constant one.
example : (fun _ : Fin 1 ↦ (1 : Rational 2 k W 2 dst)) ∉
    (extension.map diag (doubled src)).module := by
  rw [diagonal_image]
  rintro ⟨_, ⟨v, rfl⟩, hv⟩
  let ι := algebraMap (Integral 2 k W dst) (Rational 2 k W 2 dst)
  have hinj : Function.Injective ι := IsLocalization.injective _
    (Submonoid.powers_le.mpr (parameter_isRegular coeffs dst).mem_nonZeroDivisors)
  have h : ι (two dst) ^ 1 * ι (v 0) = 1 := congrFun hv 0
  have he : two dst * v 0 = 1 := hinj (by simpa only [map_mul, map_one, pow_one] using h)
  let reduce := WittVector.constantCoeff.comp (integralEquiv 2 k dst).toRingHom
  have hz : reduce (two dst) = 0 := by
    change reduce (coefficient 2 k W dst 2) = 0
    rw [map_ofNat, map_ofNat]
    exact dst.property.1
  have he' := congrArg reduce he
  rw [map_mul, hz, zero_mul, map_one] at he'
  exact zero_ne_one (congrArg Prod.fst he' : (0 : k) = 1)

#print axioms latticeScalarExtension
