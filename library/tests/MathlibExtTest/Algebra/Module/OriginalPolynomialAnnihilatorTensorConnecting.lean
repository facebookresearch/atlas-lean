/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageAnnihilatorNativeConnectingReadout
public import MathlibExtTest.Algebra.Module.OriginalPolynomialAnnihilatorReadoutFamily

/-!
# An actual nonflat annihilator-tensor connecting class

Keep the original polynomial eight-to-four source and integer-two
coefficient pair. Let D be its native connecting map, A=T/range(D), and
I=Ann_ℤ(ℤ/2). The actual tensor class 2⊗q_Dξ₁ is nonzero, detected by
the annihilator tensor readout B with value ζ₁≠0.

The native ideal inclusion j:I→ℤ is injective, but its tensor with A
kills this actual class: 2q_Dξ₁=q_Dζ₁=0. The original native connecting
map for j with coefficients D,q_D has a nonzero value on this class,
because its earned target readout is B. No flatness, expected chart
isomorphism, projective section or faithful reader is supplied.

Source: original polynomial boundary/cokernel values, the actual
annihilator tensor readout and its proved native connecting identification.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.OriginalPolynomialAnnihilatorTensorConnecting

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageAnnihilatorTensorReadout
open MathlibExt.TensorImageAnnihilatorDerivedCoefficientRow
open MathlibExt.TensorImageAnnihilatorNativeConnectingReadout
open MathlibExtTest.OriginalPolynomialImageRowBoundary
open MathlibExtTest.OriginalPolynomialImageBoundaryValues
open MathlibExtTest.OriginalPolynomialAnnihilatorReadoutFamily
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo

/-- The original connecting-cokernel primitive is q_Dξ₁. It retains the
specified original two-polynomial target before the further quotient.

Source: original polynomial image and connecting quotient projections. -/
def originalPolynomialConnectingCokernelUnit :=
  (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
    integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
      sourceProjection.ker.subtype).range.mkQ
        ((tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
          (originalPolynomialTwoImage (1 : coefficients)))

/-- The actual primitive q_Dξ₁ is killed by2 because its original double
is the native connecting value ζ₁. The quotient relation is earned from
that original value, not a supplied torsion model.

Source: original quotient doubling and native connecting-range membership. -/
theorem originalPolynomialConnectingCokernelUnit_two_zero :
    (2 : ℤ) • originalPolynomialConnectingCokernelUnit = 0 := by
  rw [originalPolynomialConnectingCokernelUnit, ← map_smul,
    originalPolynomialTwoImage_quotient_double]
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact ⟨originalPolynomialLastKernel (1 : coefficients),
    originalPolynomialImageConnecting_value (1 : coefficients)⟩

/-- The actual annihilator tensor primitive is 2⊗q_Dξ₁, with the native
coefficient ideal element2 and the original connecting cokernel class.

Source: native tensor product and the specified original primitive values. -/
def originalPolynomialAnnihilatorTensorUnit :=
  originalPolynomialAnnihilatorTwo ⊗ₜ[ℤ] originalPolynomialConnectingCokernelUnit

/-- B reads the actual primitive tensor as the nonzero original native
boundary value ζ₁. This proves nonzero tensor content without assuming
that any tensor reader is faithful.

Source: original annihilator tensor value and primitive polynomial boundary nonvanishing. -/
theorem originalPolynomialAnnihilatorTensorUnit_readout_nonzero :
    tensorImageAnnihilatorTensorReadout.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype originalPolynomialAnnihilatorTensorUnit ≠ 0 := by
  rw [originalPolynomialAnnihilatorTensorUnit, originalPolynomialConnectingCokernelUnit,
    tensorImageAnnihilatorTensorReadout_value]
  exact originalPolynomialTwoImage_one_twice_nonzero

/-- The actual annihilator tensor primitive is nonzero.

Source: its proved nonzero original tensor-readout value and native zero mapping. -/
theorem originalPolynomialAnnihilatorTensorUnit_nonzero :
    originalPolynomialAnnihilatorTensorUnit ≠ 0 := by
  intro h
  exact originalPolynomialAnnihilatorTensorUnit_readout_nonzero (by rw [h, map_zero])

/-- The actual tensor of the ideal inclusion j:I→ℤ kills the nonzero
primitive. This follows from the original two-annihilation of q_Dξ₁,
with no assumed exactness failure or tensor-kernel formula.

Source: native tensor source-map values and the actual primitive quotient relation. -/
theorem originalPolynomialAnnihilatorTensorUnit_inclusion_zero :
    (Module.annihilator ℤ (ZMod 2)).subtype.rTensor
      (((integerTwo.lTensor (coefficients ⧸ observeEight.ker)).range ⧸
        (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range) ⧸
        (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
          integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
            sourceProjection.ker.subtype).range) originalPolynomialAnnihilatorTensorUnit = 0 := by
  rw [originalPolynomialAnnihilatorTensorUnit, LinearMap.rTensor_tmul]
  change (2 : ℤ) ⊗ₜ[ℤ] originalPolynomialConnectingCokernelUnit = 0
  have h2 : (2 : ℤ) = (2 : ℤ) • (1 : ℤ) := by norm_num [zsmul_eq_mul]
  rw [h2, TensorProduct.smul_tmul, originalPolynomialConnectingCokernelUnit_two_zero,
    TensorProduct.tmul_zero]

/-- The actual tensor primitive defines a specified kernel class of the
ideal inclusion tensor map, using the proved zero value for membership.

Source: original tensor primitive and the earned inclusion tensor equation. -/
def originalPolynomialAnnihilatorTensorKernelUnit :
    ((Module.annihilator ℤ (ZMod 2)).subtype.rTensor
      (((integerTwo.lTensor (coefficients ⧸ observeEight.ker)).range ⧸
        (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range) ⧸
        (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
          integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
            sourceProjection.ker.subtype).range)).ker :=
  ⟨originalPolynomialAnnihilatorTensorUnit, originalPolynomialAnnihilatorTensorUnit_inclusion_zero⟩

/-- The original native connecting value of j with coefficients D,q_D
is nonzero on the actual primitive tensor kernel class. Its earned
target readout is B, whose value is ζ₁≠0.

Source: proved native connecting identification and actual primitive tensor-readout nonvanishing. -/
theorem originalPolynomialAnnihilatorConnectingUnit_nonzero :
    tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
        integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
          sourceProjection.ker.subtype)
      (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
        integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
          sourceProjection.ker.subtype).range.mkQ
      (tensorImageOriginalConnecting_rangeQuotient_exact integerTwo integerResidueTwo
        integerTwoResidue_exact integerResidueTwo_surjective sourceProjection.ker.subtype)
      (tensorImageOriginalConnecting_rangeQuotient_surjective integerTwo integerResidueTwo
        integerTwoResidue_exact integerResidueTwo_surjective sourceProjection.ker.subtype)
      (Module.annihilator ℤ (ZMod 2)).subtype originalPolynomialAnnihilatorTensorKernelUnit ≠ 0 := by
  intro h
  have hs := tensorImageAnnihilatorNativeConnectingReadout_eq
    integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
      sourceProjection.ker.subtype
  have hv := LinearMap.congr_fun hs originalPolynomialAnnihilatorTensorKernelUnit
  rw [LinearMap.comp_apply, h, map_zero] at hv
  exact originalPolynomialAnnihilatorTensorUnit_readout_nonzero hv.symm

end MathlibExtTest.OriginalPolynomialAnnihilatorTensorConnecting
