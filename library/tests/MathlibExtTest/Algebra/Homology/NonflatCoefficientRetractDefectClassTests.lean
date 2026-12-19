/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OppositeComparisonDefectCoefficientIsomorphisms
public import MathlibExtTest.Algebra.Homology.NonzeroKernelComparisonCokernelDefectTests

/-!
# Nonflat comparison classes survive actual coefficient retracts

For E=extendScalars(ℤ→ZMod2) and original f=×2, the actual cokernel of
kernelComparison f E contains the nonzero class of z=1⊗1. If E is an
actual coefficient retract of G, the defect split identity sends this class
to a nonzero G-defect class. The E=G identity specialization retains a
concrete nonflat witness; no failure or nonzero conclusion is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonflatCoefficientRetractDefectClass

open MathlibExtTest.NonflatCokernelComparisonKernelContrast
open MathlibExtTest.NonzeroKernelComparisonCokernelDefect

variable (G : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod 2)) [G.PreservesZeroMorphisms]
  (i : E ⟶ G) (r : G ⟶ E) (hir : i ≫ r = 𝟙 E)
  [HasKernel (G.map f)] [HasCokernel (kernelComparison f G)]

/-- **The actual nonflat comparison quotient class survives an arbitrary coefficient retract.**
For E=extendScalars(ℤ→ZMod2), original f=×2 and actual i:E→G,r:G→E
with i;r=id_E, apply the canonical cokerκker coefficient map to the actual
nonzero πκE(zK). If its image were zero, the defect retract identity would
return zero, contradicting the original tensor-derived nonzero quotient class.

Source: derived here.
-/
theorem original_nonflat_class_survives_coefficient_retract :
    kernelComparisonCokernelCoefficientMap E G i f
        (cokernel.π (kernelComparison f E) original_z_kernel_element) ≠ 0 := by
  intro hz
  have h := congrArg (kernelComparisonCokernelCoefficientMap G E r f) hz
  have hid := kernelComparisonCokernelCoefficientMap_retract E G f i r hir
  have hv := congrArg (fun a : cokernel (kernelComparison f E) ⟶
      cokernel (kernelComparison f E) =>
        a (cokernel.π (kernelComparison f E) original_z_kernel_element)) hid
  apply original_kernelComparison_cokernel_projection_ne_zero
  calc
    cokernel.π (kernelComparison f E) original_z_kernel_element =
        kernelComparisonCokernelCoefficientMap G E r f
          (kernelComparisonCokernelCoefficientMap E G i f
            (cokernel.π (kernelComparison f E) original_z_kernel_element)) := by
      simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using hv.symm
    _ = 0 := by simpa only [map_zero] using h

/-- **The identity coefficient specialization still has a nonzero nonflat quotient class.**
For the same actual E,f,zK, set i=r=id_E. The coefficient defect identity
map fixes πκE(zK), so its image is nonzero by the native tensor witness.
This is an original integral-to-Mod2 control on the actual comparison cokernel.

Source: derived here.
-/
theorem original_nonflat_class_identity_image_ne_zero :
    kernelComparisonCokernelCoefficientMap E E (𝟙 E) f
        (cokernel.π (kernelComparison f E) original_z_kernel_element) ≠ 0 := by
  simpa only [kernelComparisonCokernelCoefficientMap_id, ModuleCat.id_apply] using
    original_kernelComparison_cokernel_projection_ne_zero

end MathlibExtTest.NonflatCoefficientRetractDefectClass
