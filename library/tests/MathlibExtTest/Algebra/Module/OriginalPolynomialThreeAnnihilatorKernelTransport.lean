/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorAnnihilatorSemilinearSourceKernels
public import MathlibExtTest.Algebra.Module.OriginalPolynomialThreeCoefficientPrimitive

/-!
# An actual surviving annihilator tensor-kernel primitive

Keep the original polynomial coefficient and source data. The actual
integer-three coefficient maps are nonidentity and their middle integer
map is not surjective. Their last residue map is surjective, earning
the coefficient-ideal map for the identity ring homomorphism.

The actual semilinear annihilator tensor-kernel transport fixes the
original nonzero primitive2⊗q_Dξ₁. Its readout remains the nonzero
original boundary valueζ₁. This is a concrete surviving original class,
not a supplied faithful-reader or coefficient-isomorphism outcome.

Common notation: \(I_R=\operatorname{Ann}_R(C_2)\), \(A_R=T_R/\operatorname{range}D_R\),
\(\Lambda_R:I_R\to\operatorname{Hom}_R(A_R,T_R)\), and \(B_R:I_R\otimes_R A_R\to T_R\).
\(\xi_1\) is the original two-polynomial target, \(\zeta_1\) its nonzero boundary double,
and \(x_0=2\otimes q_D\xi_1\) is the original annihilator tensor-kernel primitive.

Source: original coefficient/cokernel fixed values, actual source-kernel
transport and primitive annihilator tensor-readout nonvanishing.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.OriginalPolynomialThreeAnnihilatorKernelTransport

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap
open MathlibExt.TensorAnnihilatorScalarCoefficientLaws
open MathlibExt.TensorAnnihilatorSemilinearSourceKernels
open MathlibExt.TensorImageAnnihilatorTensorReadout
open MathlibExtTest.OriginalPolynomialImageRowBoundary
open MathlibExtTest.OriginalPolynomialAnnihilatorReadoutFamily
open MathlibExtTest.OriginalPolynomialAnnihilatorTensorConnecting
open MathlibExtTest.OriginalPolynomialThreeCoefficientPrimitive
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo

/-- The actual integer-three coefficient transformation fixes the
original annihilator tensor-kernel primitive. Its source and target
are the same native kernel, with the original scalar two and quotient
class retained.

\(\kappa_{I,3}(x_0)=x_0\), where \(x_0=2\otimes q_D\xi_1\) is the actual primitive.

Source: actual kernel-map values and the original primitive coefficient fixed values. -/
theorem originalPolynomialThreeAnnihilatorKernelPrimitive_fixed :
    annihilatorSemilinearTensorKernelMap.{0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0} (RingHom.id ℤ)
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
      sourceProjection.ker.subtype sourceProjection.ker.subtype
      LinearMap.id LinearMap.id ((3 : ℤ) • LinearMap.id) ((3 : ℤ) • LinearMap.id)
      ((3 : ℤ) • LinearMap.id) (annihilatorScalarCoefficient_square integerTwo (3 : ℤ))
      (annihilatorScalarCoefficient_square integerResidueTwo (3 : ℤ)) (by simp)
      originalResidueThreeCoefficient_surjective LinearMap.id (by rfl)
      originalPolynomialAnnihilatorTensorKernelUnit = originalPolynomialAnnihilatorTensorKernelUnit := by
  apply Subtype.ext
  rw [annihilatorSemilinearTensorKernelMap_value]
  change TensorProduct.map
      (coefficientSemilinearAnnihilatorMap (RingHom.id ℤ)
        ((3 : ℤ) • (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2))
        originalResidueThreeCoefficient_surjective) _
      (originalPolynomialAnnihilatorTwo ⊗ₜ[ℤ] originalPolynomialConnectingCokernelUnit) =
    originalPolynomialAnnihilatorTwo ⊗ₜ[ℤ] originalPolynomialConnectingCokernelUnit
  rw [TensorProduct.map_tmul, originalPolynomialThreeCoefficient_cokernelPrimitive_fixed]
  have hi : coefficientSemilinearAnnihilatorMap (RingHom.id ℤ)
      ((3 : ℤ) • (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2))
      originalResidueThreeCoefficient_surjective originalPolynomialAnnihilatorTwo =
      originalPolynomialAnnihilatorTwo := by
    apply Subtype.ext
    rfl
  rw [hi]

/-- The actual transported primitive remains nonzero. Its underlying
original class has a proved nonzero tensor readout, even though the
integer-three coefficient map was not surjective.

\(\kappa_{I,3}(x_0)\ne0\) in the original annihilator tensor kernel.

Source: the actual primitive fixed equation and original tensor nonvanishing. -/
theorem originalPolynomialThreeAnnihilatorKernelPrimitive_nonzero :
    annihilatorSemilinearTensorKernelMap.{0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0} (RingHom.id ℤ)
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
      sourceProjection.ker.subtype sourceProjection.ker.subtype
      LinearMap.id LinearMap.id ((3 : ℤ) • LinearMap.id) ((3 : ℤ) • LinearMap.id)
      ((3 : ℤ) • LinearMap.id) (annihilatorScalarCoefficient_square integerTwo (3 : ℤ))
      (annihilatorScalarCoefficient_square integerResidueTwo (3 : ℤ)) (by simp)
      originalResidueThreeCoefficient_surjective LinearMap.id (by rfl)
      originalPolynomialAnnihilatorTensorKernelUnit ≠ 0 := by
  rw [originalPolynomialThreeAnnihilatorKernelPrimitive_fixed]
  intro h
  exact originalPolynomialAnnihilatorTensorUnit_nonzero (congrArg Subtype.val h)

end MathlibExtTest.OriginalPolynomialThreeAnnihilatorKernelTransport
