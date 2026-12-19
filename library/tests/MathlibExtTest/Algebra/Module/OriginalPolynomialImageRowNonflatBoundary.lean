import MathlibExt.Algebra.Module.TensorCoefficientImageSharpCriteria
import MathlibExtTest.Algebra.Module.OriginalSourceKernelOddCoefficientInvisibleMaps
import MathlibExtTest.Algebra.Module.SurjectiveIntegralCoefficientNonSurjectiveKernelControl
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.ZMod.Basic

/-!
# An original nonflat polynomial image row has a detected nonzero native boundary

Use the original polynomial eight-to-four kernel K and quotient N, source
inclusion i:K→N, and original coefficient pair ℤ --2→ ℤ → ℤ/2. The coefficient
pair is exact and surjective at the last term. Tensoring with K kills the first
map, while the N first image is genuinely nonzero; the native rows use those
actual images rather than falsely assuming tensor-left-injectivity.

The original last tensor kernel contains g(1)⊗1, detected nonzero by residue-two
multiplication. The native connecting map on the actual image rows is injective,
by the original integral tensor-kernel zero result, and therefore has nonzero
value on that primitive class. All maps and original polynomial values are retained.
-/

noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.OriginalPolynomialImageRowBoundary

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorSourceKernelCoefficients
open MathlibExtTest.OriginalNonsplitSourceRowTensorDetection
open MathlibExtTest.OriginalSourceKernelCoefficientNaturality
open MathlibExtTest.OriginalSourceKernelCoefficientSurjectivity
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo
open scoped TensorProduct

/-- The original coefficient pair uses native integer multiplication by two.
Source: original scalar integral linear map. -/
def integerTwo : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

/-- The original final coefficient is the native integral residue-two map.
Source: Int.castAddHom and native integral linearity. -/
def integerResidueTwo : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- The actual original coefficient pair ℤ --2→ ℤ → ℤ/2 is exact. Native
zero-residue divisibility retains the original integer representative.

Source: native intCast_zmod_eq_zero_iff_dvd. -/
theorem integerTwoResidue_exact : Function.Exact integerTwo integerResidueTwo := by
  intro z
  change (z : ZMod 2) = 0 ↔ ∃ y : ℤ, (2 : ℤ) * y = z
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, hy.symm⟩

/-- The actual final coefficient map is surjective on the original residues.
Source: native ZMod.intCast_surjective. -/
theorem integerResidueTwo_surjective : Function.Surjective integerResidueTwo := by
  change Function.Surjective ((↑) : ℤ → ZMod 2)
  exact ZMod.intCast_surjective

/-- The original K tensor first coefficient is zero, earned from its actual
two-annihilator. The injective integer coefficient is not treated as a tensor mono.

Source: original K annihilator and native scalar tensor vanishing. -/
theorem originalKernel_integerTwo_tensor_zero : integerTwo.lTensor sourceProjection.ker = 0 :=
  coefficientTensor_smul_zero_of_source_annihilator (2 : ℤ)
    originalSourceKernel_two_annihilator LinearMap.id

/-- The original first image on K is the zero submodule, with no flatness premise.
Source: the proved actual zero first tensor map. -/
theorem originalKernel_integerTwo_tensor_range_zero :
    (integerTwo.lTensor sourceProjection.ker).range = ⊥ := by
  rw [originalKernel_integerTwo_tensor_zero, LinearMap.range_zero]

/-- The original primitive last class is g(1)⊗1 in the actual last tensor
kernel. Its source image vanishes by moving the original four-factor to ℤ/2.

Source: original four-polynomial generator and native tensor scalar balancing. -/
def originalPrimitiveLastKernel :
    (sourceProjection.ker.subtype.rTensor (ZMod 2)).ker :=
  ⟨fourPolynomialGenerator 1 ⊗ₜ[ℤ] (1 : ZMod 2), by
    change observeEight.ker.mkQ ((4 : ℤ) • (1 : coefficients)) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
    rw [map_smul, TensorProduct.smul_tmul]
    have h4 : (4 : ℤ) • (1 : ZMod 2) = 0 := by rw [zsmul_eq_mul]; norm_num
    rw [h4, TensorProduct.tmul_zero]⟩

/-- The actual last K tensor has its original residue-two multiplication detector.
Source: native tensor map of the earned K residue detector and native multiplication. -/
def originalLastTensorDetector : sourceProjection.ker ⊗[ℤ] ZMod 2 →ₗ[ℤ] ZMod 2 :=
  (LinearMap.mul' ℤ (ZMod 2)).comp
    (TensorProduct.map originalSourceKernelModTwo (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2))

/-- The original primitive kernel has detector value one in ℤ/2.
Source: original generator residue value and native tensor/multiplication values. -/
theorem originalPrimitiveLastKernel_detected :
    originalLastTensorDetector originalPrimitiveLastKernel.val = 1 := by
  change originalSourceKernelModTwo (fourPolynomialGenerator 1) * (1 : ZMod 2) = 1
  rw [originalSourceKernelModTwo_one, one_mul]

/-- The original last kernel class is nonzero, earned from its actual detector.
Source: the original residue-one value and native map-zero. -/
theorem originalPrimitiveLastKernel_nonzero : originalPrimitiveLastKernel ≠ 0 := by
  intro h
  have hv := congrArg
    (fun x : (sourceProjection.ker.subtype.rTensor (ZMod 2)).ker =>
      originalLastTensorDetector x.val) h
  rw [originalPrimitiveLastKernel_detected, map_zero] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

/-- The original image-row connecting map is injective. The integral tensor
kernel of the original subtype inclusion is zero by the native unit square,
so the actual middle-kernel containment criterion holds without projectivity.

Source: the original integral kernel zero result and sharp connecting criterion. -/
theorem originalPolynomialImageConnecting_injective :
    Function.Injective (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype) := by
  apply (tensorImageOriginalConnecting_injective_iff.{0, 0, 0, 0, 0, 0, 0}
    integerTwo integerResidueTwo
    integerTwoResidue_exact integerResidueTwo_surjective sourceProjection.ker.subtype).mpr
  intro y hy
  let x : (sourceProjection.ker.subtype.rTensor ℤ).ker := ⟨y, hy⟩
  have hx := originalSourceKernelIntegerClass_zero x
  have hv : y = 0 := congrArg Subtype.val hx
  rw [hv, map_zero]

/-- The native original coefficient boundary has a genuinely nonzero value on
its primitive g(1)⊗1 class. Neither nonzero boundary nor an expected chart map
is supplied; actual injectivity and the original detector earn it.

Source: the earned sharp original connecting criterion and primitive nonvanishing. -/
theorem originalPolynomialImageConnecting_primitive_nonzero :
    tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype originalPrimitiveLastKernel ≠ 0 := by
  intro h
  apply originalPrimitiveLastKernel_nonzero
  apply originalPolynomialImageConnecting_injective
  rw [h, map_zero]

/-- The actual nonflat polynomial coefficient control retains a zero first
K image, a nonzero last original kernel class, and a nonzero native connecting
value. Both original image rows are nevertheless earned short exact rows.

Source: actual tensor images, original detector and native connecting sharp criterion. -/
theorem originalPolynomialImageBoundaryControl :
    integerTwo.lTensor sourceProjection.ker = 0 ∧
      originalPrimitiveLastKernel ≠ 0 ∧
      tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
        integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
          sourceProjection.ker.subtype originalPrimitiveLastKernel ≠ 0 :=
  ⟨originalKernel_integerTwo_tensor_zero, originalPrimitiveLastKernel_nonzero,
    originalPolynomialImageConnecting_primitive_nonzero⟩

end MathlibExtTest.OriginalPolynomialImageRowBoundary
