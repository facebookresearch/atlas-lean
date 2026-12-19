/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ComparisonDefectAdditiveCoefficients
public import MathlibExtTest.Algebra.Homology.NonflatCoefficientRetractDefectClassTests

/-!
# A zero coefficient map kills a genuine nonflat comparison class

For E=extendScalars(ℤ→ZMod2) and original f=×2, the cokernel of its kernel
comparison has the actual nonzero class πκE(zK), with z=1⊗1. The zero
coefficient transformation E→E induces the zero defect map and kills this
class. Thus the coefficient-retract hypothesis is meaningful; an arbitrary
natural coefficient map need not preserve a nonzero comparison defect.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonflatZeroCoefficientDefectClass

open MathlibExtTest.NonflatCokernelComparisonKernelContrast
open MathlibExtTest.NonzeroKernelComparisonCokernelDefect

/-- **A zero coefficient transformation kills the actual nonzero nonflat defect class.**
For E,f=×2,zK as above, the generic zero-coefficient defect law makes the
map on cokerκker equal to zero. Its value at the tensor-derived πκE(zK)
is therefore zero, while the original class remains nonzero.

Source: derived here.
-/
theorem original_nonflat_class_zero_coefficient_image :
    kernelComparisonCokernelCoefficientMap E E 0 f
        (cokernel.π (kernelComparison f E) original_z_kernel_element) = 0 := by
  rw [kernelComparisonCokernelCoefficientMap_zero]
  rfl

/-- **The zero coefficient map is not injective on the actual nonflat comparison cokernel.**
For the original E,f, the nonzero class πκE(zK) and zero have the same
image under the zero coefficient defect map. Injectivity would identify them,
contradicting the native nonzero tensor quotient witness.

Source: derived here.
-/
theorem original_nonflat_zero_coefficient_defect_not_injective :
    ¬ Function.Injective (kernelComparisonCokernelCoefficientMap E E 0 f) := by
  intro hi
  apply original_kernelComparison_cokernel_projection_ne_zero
  apply hi
  rw [original_nonflat_class_zero_coefficient_image, map_zero]

/-- **The zero coefficient defect map differs from its identity coefficient map.**
For E,f and actual nonzero πκE(zK), zero coefficients kill the class and
identity coefficients fix it. Equality of the two native defect arrows
would force the original class to vanish, so the maps are distinct.

Source: derived here.
-/
theorem original_nonflat_zero_coefficient_defect_ne_identity :
    kernelComparisonCokernelCoefficientMap E E 0 f ≠
      kernelComparisonCokernelCoefficientMap E E (𝟙 E) f := by
  intro h
  have hv := congrArg (fun a : cokernel (kernelComparison f E) ⟶
      cokernel (kernelComparison f E) =>
        a (cokernel.π (kernelComparison f E) original_z_kernel_element)) h
  rw [original_nonflat_class_zero_coefficient_image,
    kernelComparisonCokernelCoefficientMap_id] at hv
  apply original_kernelComparison_cokernel_projection_ne_zero
  simpa only [ModuleCat.id_apply] using hv.symm

end MathlibExtTest.NonflatZeroCoefficientDefectClass
