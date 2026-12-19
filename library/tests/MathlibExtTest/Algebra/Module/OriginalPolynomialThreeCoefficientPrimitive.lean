/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorAnnihilatorScalarCoefficientLaws
public import MathlibExt.Algebra.Module.TensorAnnihilatorSemilinearReadoutNaturality
public import MathlibExtTest.Algebra.Module.OriginalPolynomialAnnihilatorTensorConnecting

/-!
# A surviving nonidentity original polynomial coefficient primitive

Keep the original polynomial eight-to-four source and coefficient pair
ℤ --2→ ℤ → ℤ/2. The identity ring map and actual coefficient maps3•id
give a semilinear coefficient transformation. Integer-three is not
surjective, while its actual last residue map is the identity and is
surjective. No isomorphic coefficient model is supplied.

The actual connecting-cokernel comparison fixes the original primitive
q_Dξ₁, because that class is killed by2. The target comparison fixes
its nonzero readout value ζ₁, also killed by2. Thus the nonidentity
coefficient transformation preserves the genuine annihilator tensor
readout primitive, contrasting with the noninjective Mod8 ideal-map
control without a faithful-reader hypothesis.

Common notation: \(I_R=\operatorname{Ann}_R(C_2)\), \(A_R=T_R/\operatorname{range}D_R\),
\(\Lambda_R:I_R\to\operatorname{Hom}_R(A_R,T_R)\), and \(B_R:I_R\otimes_R A_R\to T_R\).
\(\xi_1\) is the original two-polynomial target, \(\zeta_1\) its nonzero boundary double,
and \(x_0=2\otimes q_D\xi_1\) is the original annihilator tensor-kernel primitive.

Source: actual scalar coefficient laws, original polynomial torsion
values and native semilinear annihilator readout naturality.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.OriginalPolynomialThreeCoefficientPrimitive

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearScalarReadouts
open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap
open MathlibExt.TensorAnnihilatorScalarCoefficientLaws
open MathlibExt.TensorImageAnnihilatorTensorReadout
open MathlibExtTest.OriginalPolynomialImageRowBoundary
open MathlibExtTest.OriginalPolynomialImageBoundaryValues
open MathlibExtTest.OriginalPolynomialAnnihilatorTensorConnecting
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo

/-- The actual integer-three coefficient map is not surjective: the
original coefficient1 has no integer-three preimage.

\(3\,\mathrm{id}_{\mathbb Z}\text{ is not surjective}\).

Source: native scalar-map value and integer divisibility. -/
theorem originalIntegerThreeCoefficient_not_surjective :
    ¬ Function.Surjective ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  intro h
  obtain ⟨z, hz⟩ := h 1
  have he : (3 : ℤ) * z = 1 := by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, zsmul_eq_mul] using hz
  have hd : (3 : ℤ) ∣ 1 := ⟨z, he.symm⟩
  norm_num at hd

/-- The actual residue-three coefficient map on ℤ/2 is the identity.
It therefore earns last-coefficient surjectivity, without a ring-map
or integer-coefficient surjectivity premise.

\(3\,\mathrm{id}_{\mathbb Z/2}=\mathrm{id}_{\mathbb Z/2}\).

Source: native integer scalar multiplication on the original residue module. -/
theorem originalResidueThreeCoefficient_identity :
    (3 : ℤ) • (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) = LinearMap.id := by
  apply LinearMap.ext
  intro c
  change (3 : ℤ) • c = c
  rw [zsmul_eq_mul]
  norm_num

/-- The actual last residue-three coefficient map is surjective.

\(3\,\mathrm{id}_{\mathbb Z/2}\text{ is surjective}\).

Source: its earned original identity equation. -/
theorem originalResidueThreeCoefficient_surjective :
    Function.Surjective ((3 : ℤ) • (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2)) := by
  rw [originalResidueThreeCoefficient_identity]
  intro c
  exact ⟨c, rfl⟩

/-- The actual semilinear connecting-cokernel comparison for the
three coefficient maps fixes the specified original primitive q_Dξ₁.
Its proof uses the native scalar map and the actual two-annihilation
of this original quotient class.

\(\Psi_{A,3}(q_D\xi_1)=q_D\xi_1\).

Source: scalar coefficient comparison and the original primitive torsion relation. -/
theorem originalPolynomialThreeCoefficient_cokernelPrimitive_fixed :
    tensorImageSemilinearConnectingCokernelMap.{0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0} (RingHom.id ℤ)
        integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype sourceProjection.ker.subtype
        LinearMap.id LinearMap.id ((3 : ℤ) • LinearMap.id) ((3 : ℤ) • LinearMap.id)
        ((3 : ℤ) • LinearMap.id)
        (annihilatorScalarCoefficient_square integerTwo (3 : ℤ))
        (annihilatorScalarCoefficient_square integerResidueTwo (3 : ℤ)) (by simp)
        originalPolynomialConnectingCokernelUnit = originalPolynomialConnectingCokernelUnit := by
  rw [annihilatorSemilinearConnectingQuotient_scalar]
  change (3 : ℤ) • originalPolynomialConnectingCokernelUnit =
    originalPolynomialConnectingCokernelUnit
  have h3 : (3 : ℤ) = 1 + 2 := by norm_num
  rw [h3, add_smul, one_smul, originalPolynomialConnectingCokernelUnit_two_zero, add_zero]

/-- The actual original target comparison fixes ζ₁, the nonzero
primitive readout value. This uses its earned two-annihilation and
keeps the original first image quotient.

\(\Psi_{T,3}(\zeta_1)=\zeta_1\).

Source: scalar image-quotient comparison and primitive boundary torsion. -/
theorem originalPolynomialThreeCoefficient_targetPrimitive_fixed :
    tensorImageSemilinearCokernelMap (RingHom.id ℤ) integerTwo integerTwo
      sourceProjection.ker.subtype sourceProjection.ker.subtype LinearMap.id LinearMap.id
        ((3 : ℤ) • LinearMap.id) ((3 : ℤ) • LinearMap.id)
        (annihilatorScalarCoefficient_square integerTwo (3 : ℤ)) (by simp)
        ((tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
          (originalPolynomialFourImage (1 : coefficients))) =
      (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
        (originalPolynomialFourImage (1 : coefficients)) := by
  rw [annihilatorSemilinearImageQuotient_scalar]
  change (3 : ℤ) • (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
      (originalPolynomialFourImage (1 : coefficients)) =
    (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
      (originalPolynomialFourImage (1 : coefficients))
  have h3 : (3 : ℤ) = 1 + 2 := by norm_num
  rw [h3, add_smul, one_smul, originalPolynomialFourImage_quotient_two_zero, add_zero]

/-- The actual three-coefficient target comparison retains a nonzero
original primitive. This is a concrete surviving readout class despite
the non-surjective original integer-three coefficient map.

\(\Psi_{T,3}(\zeta_1)=\zeta_1\ne0\).

Source: the actual primitive fixed-value equation and original boundary nonvanishing. -/
theorem originalPolynomialThreeCoefficient_targetPrimitive_nonzero :
    tensorImageSemilinearCokernelMap (RingHom.id ℤ) integerTwo integerTwo
      sourceProjection.ker.subtype sourceProjection.ker.subtype LinearMap.id LinearMap.id
        ((3 : ℤ) • LinearMap.id) ((3 : ℤ) • LinearMap.id)
        (annihilatorScalarCoefficient_square integerTwo (3 : ℤ)) (by simp)
        ((tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
          (originalPolynomialFourImage (1 : coefficients))) ≠ 0 := by
  rw [originalPolynomialThreeCoefficient_targetPrimitive_fixed]
  exact originalPolynomialFourImage_one_quotient_nonzero

end MathlibExtTest.OriginalPolynomialThreeCoefficientPrimitive
