import MathlibExt.Algebra.Module.TensorSourceKernelStructuralCoefficientLifts
import MathlibExtTest.Algebra.Module.OriginalSourceKernelOddCoefficientInvisibleMaps
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# An injective original coefficient can fail injectivity on actual tensor kernels

Use the actual polynomial source kernel K from the original eight-to-four
projection. Its original four-class g(1) is nonzero and K is two-annihilated.
The actual zero source observation K→ℤ[X]/8ℤ[X] has a tensor kernel containing
g(1)⊗1∈K⊗ℤℤ, detected by the native tensor right-unit isomorphism.

The original integer-two coefficient ℤ→ℤ is injective, but its actual induced
map on this nonzero tensor kernel is zero and noninjective. This complements
the original ℤ/6 coefficient-three control; neither preservation nor reflection
of injectivity follows from the tensor-kernel reader without further hypotheses.

All maps retain the original K, quotient and tensor elements. The zero source
observation is an explicit native linear map, not an assumed zero kernel model.
-/

noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.OriginalSourceKernelCoefficientNaturality

open MathlibExt.TensorSourceKernelCoefficients
open MathlibExtTest.OriginalNonsplitSourceRowTensorDetection
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo
open scoped TensorProduct

/-- The actual zero observation keeps the original kernel and original
polynomial quotient. It is the native zero integral linear map K→ℤ[X]/8ℤ[X].

Source: the original carriers and native linear-map zero. -/
def originalZeroSourceObservation : sourceProjection.ker →ₗ[ℤ]
    (coefficients ⧸ observeEight.ker) := 0

/-- The original tensor g(1)⊗1 belongs to the actual tensor kernel of the zero
observation with integral coefficients. Membership is proved by native zero-tensor mapping.

Source: native `LinearMap.rTensor_zero`. -/
def originalZeroObservationIntegerClass :
    (originalZeroSourceObservation.rTensor ℤ).ker :=
  ⟨fourPolynomialGenerator 1 ⊗ₜ[ℤ] (1 : ℤ), by
    change (0 : sourceProjection.ker →ₗ[ℤ] (coefficients ⧸ observeEight.ker)).rTensor ℤ
      (fourPolynomialGenerator 1 ⊗ₜ[ℤ] (1 : ℤ)) = 0
    rw [LinearMap.rTensor_zero, LinearMap.zero_apply]⟩

/-- The native right-unit tensor equivalence reads the actual original class
as g(1)∈K. Thus the specified tensor retains its original nonzero coefficient.

Source: native `TensorProduct.rid_tmul`. -/
theorem originalZeroObservationIntegerClass_unit_reader :
    (TensorProduct.rid ℤ sourceProjection.ker) originalZeroObservationIntegerClass.val =
      fourPolynomialGenerator 1 := by
  change (TensorProduct.rid ℤ sourceProjection.ker)
    (fourPolynomialGenerator 1 ⊗ₜ[ℤ] (1 : ℤ)) = fourPolynomialGenerator 1
  rw [TensorProduct.rid_tmul, one_smul]

/-- The original integral tensor-kernel class is nonzero, earned from the native
unit reader and original generator nonvanishing, without a nonzero tensor premise.

Source: original g(1) nonvanishing and native map-zero. -/
theorem originalZeroObservationIntegerClass_nonzero : originalZeroObservationIntegerClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : (originalZeroSourceObservation.rTensor ℤ).ker =>
    (TensorProduct.rid ℤ sourceProjection.ker) x.val) h
  rw [originalZeroObservationIntegerClass_unit_reader, map_zero] at hv
  exact fourPolynomialGenerator_one_ne_zero hv

/-- Integer two induces the zero actual kernel coefficient map for the zero
observation, because the original K is two-annihilated. The coefficient itself
is retained as the original multiplication map on ℤ.

Source: the earned original K annihilator and scalar coefficient invisibility. -/
theorem originalZeroObservationIntegerTwo_kernel_map_zero :
    sourceTensorKernelCoefficientMap originalZeroSourceObservation
      ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) = 0 :=
  sourceTensorKernelCoefficientMap_smul_zero_of_source_annihilator
    originalZeroSourceObservation (2 : ℤ) originalSourceKernel_two_annihilator LinearMap.id

/-- The actual induced kernel coefficient map is noninjective: it kills the
specified original nonzero integral tensor class and also zero.

Source: the earned zero coefficient-kernel map and native map-zero evaluation. -/
theorem originalZeroObservationIntegerTwo_kernel_not_injective :
    ¬ Function.Injective (sourceTensorKernelCoefficientMap originalZeroSourceObservation
      ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) := by
  intro hi
  apply originalZeroObservationIntegerClass_nonzero
  apply hi
  rw [originalZeroObservationIntegerTwo_kernel_map_zero, LinearMap.zero_apply,
    LinearMap.zero_apply]

/-- The original integer-two coefficient is injective before the tensor-kernel
reader: 2x=2y implies x=y in the actual source ℤ.

Source: native cancellation in the original integer ring. -/
theorem integerTwo_original_coefficient_injective :
    Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  exact (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)) h

/-- The genuine control retains an injective original coefficient, a nonzero
actual tensor-kernel class, and a noninjective induced kernel map. No flatness,
faithfulness, projectivity or expected tensor result is assumed.

Source: the original integer cancellation, unit tensor reader and K annihilator. -/
theorem injectiveOriginalCoefficientNoninjectiveKernelControl :
    Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      originalZeroObservationIntegerClass ≠ 0 ∧
      ¬ Function.Injective (sourceTensorKernelCoefficientMap originalZeroSourceObservation
        ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) :=
  ⟨integerTwo_original_coefficient_injective, originalZeroObservationIntegerClass_nonzero,
    originalZeroObservationIntegerTwo_kernel_not_injective⟩

end MathlibExtTest.OriginalSourceKernelCoefficientNaturality
