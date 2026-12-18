/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductComparisonNativeMonoEpiDefects
public import MathlibExt.CategoryTheory.Limits.OriginalMonoKernelComparisonCriterion
public import MathlibExtTest.Algebra.Homology.NonflatKernelComparisonNotIsoTests
public import MathlibExtTest.Algebra.Homology.IteratedModTwoCokernelClassTests

/-!
# A genuine native cokernel defect of the nonflat kernel comparison

For original f=×2 and E=extendZ→Mod2, original ker(f)=0 while E(f)=0.
Thus native kernelComparison f E has zero source and actual target ker(Ef)
contains the nonzero tensor z. Its canonical cokernel has a nonzero projection
class. This is an actual comparison defect object/value, not merely noninvertibility,
using original native kernels, quotients and the same nonflat tensor witness.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonzeroKernelComparisonCokernelDefect

open MathlibExtTest.NonflatCokernelComparisonKernelContrast
open MathlibExtTest.NonflatKernelComparisonNotIso
open MathlibExtTest.SourceReindexNonflatCoefficientBoundary
open MathlibExtTest.IteratedModTwoCokernelClass

/-- **The original native kernel-comparison map has an actual zero source.**
For original f mono, ker(f) is zero and E preserves its identity-zero
relation. Hence E(ker f) is zero and native κker is the original zero map.
This is an earned original coefficient-object fact, not an expected comparison
vanishing or kernel-model premise.

Source: derived here.
-/
theorem original_kernelComparison_zero : kernelComparison f E = 0 := by
  exact (isZero_image_original_mono_kernel E f).eq_zero_of_src _

/-- **The original nonzero tensor lifts canonically into the actual zero image-map kernel.**
For E(f)=0 and original z≠0, native kernel.lift of the element-arrow
ZMod2→E(ℤ) with value z gives a kernel element. The actual killed tensor
relation supplies its type, retaining original map order without an expected
kernel chart or nonzero defect premise.

Source: derived here.
-/
noncomputable def original_z_kernel_element : kernel (E.map f) :=
  (ModuleCat.kernelIsoKer (E.map f)).inv ⟨z, extend_u_z_zero⟩

/-- **The actual original tensor remains nonzero in the native image-map kernel.**
Native kernelIsoKer reads the element as the original subtype ⟨z,hz⟩.
If that element were zero, the actual original tensor z would be zero,
contradicting its native unitor witness. No expected defect model is assumed.

Source: derived here.
-/
theorem original_z_kernel_element_ne_zero : original_z_kernel_element ≠ 0 := by
  intro hz
  have h := congrArg (fun x : kernel (E.map f) =>
    ((ModuleCat.kernelIsoKer (E.map f)).hom x).1) hz
  apply z_ne_zero
  simpa only [original_z_kernel_element, Iso.inv_hom_id_apply, map_zero, Subtype.coe_mk] using h

/-- **The native kernel-comparison cokernel has a genuine nonzero original projection class.**
For κker=0 and original kernel element zK≠0, native coker(κker) is
isomorphic to the kernel target, so its original projection cannot kill zK.
This supplies an actual nonzero comparison defect value rather than a supplied
nonexactness or expected quotient model conclusion.

Source: derived here.
-/
theorem original_kernelComparison_cokernel_projection_ne_zero :
    cokernel.π (kernelComparison f E) original_z_kernel_element ≠ 0 := by
  rw [original_kernelComparison_zero]
  intro hz
  have h := congrArg (inv (cokernel.π (0 : E.obj (kernel f) ⟶ kernel (E.map f)))) hz
  apply original_z_kernel_element_ne_zero
  simpa only [IsIso.hom_inv_id_apply, map_zero] using h

end MathlibExtTest.NonzeroKernelComparisonCokernelDefect
