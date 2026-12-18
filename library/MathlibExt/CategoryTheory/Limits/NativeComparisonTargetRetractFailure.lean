/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.NativeComparisonTargetRetractIdentity

/-!
# Comparison failure under actual retract-detecting target composites

An actual natural retract id_D◁E⋙U recovers original D-arrows and earns E
faithfulness. Original coefficient failures to preserve mono or epi therefore
persist after target E, and the corresponding native comparisons fail epi or
mono. This is a target-retract detection theorem on original arrows, independent
of target exactness or kernel/cokernel preservation, with no expected comparison
model or failure result assumed as a data field.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD uK vK

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {K : Type uK} [Category.{vK} K] [Abelian K]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (E : D ⥤ K) [E.PreservesZeroMorphisms] (U : K ⥤ D)
  (r : Retract (𝟭 D) (E ⋙ U)) {X Y : C} (f : X ⟶ Y)

include U r

/-- **Actual target identity retracts preserve original-mono comparison failure.**
For original mono f with F(f) nonmono and actual id_D◁E⋙U, the
original target map recovery earns E faithfulness. Native original-mono criteria
then force κker_(F⋙E) non-epi, without assuming E preserves monos, arbitrary
kernels or an expected comparison/failure outcome.

Source: derived here.
-/
theorem kernelComparison_not_epi_after_target_identity_retract [Mono f] [HasKernel f]
    (hF : ¬ Mono (F.map f)) : ¬ Epi (kernelComparison f (F ⋙ E)) := by
  letI := faithful_of_target_identity_retract E U r
  exact kernelComparison_not_epi_after_faithful_target F E f hF

/-- **Actual target identity retracts preserve original-epi comparison failure.**
For original epi f with F(f) non-epi, actual id_D◁E⋙U makes E faithful
by original arrow recovery. The native cokernel comparison of F⋙E cannot
be mono, independently of E right exactness or cokernel preservation. All
original coefficient directions and native comparison objects remain unchanged.

Source: derived here.
-/
theorem cokernelComparison_not_mono_after_target_identity_retract [Epi f] [HasCokernel f]
    (hF : ¬ Epi (F.map f)) : ¬ Mono (cokernelComparison f (F ⋙ E)) := by
  letI := faithful_of_target_identity_retract E U r
  exact cokernelComparison_not_mono_after_faithful_target F E f hF

end CategoryTheory.Limits
