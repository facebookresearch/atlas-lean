/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.Maps

/-!
# The actual kernel defect of a right exact presentation comparison

The mapped kernel inclusion is the native kernel comparison followed by
the native mapped-presentation kernel inclusion. Since the latter is
monic, the two kernels are canonically isomorphic. The native kernel of
the mapped inclusion can consequently be used as the first term of an
actual short exact comparison row. Its last epimorphism is earned from
preservation of the original presentation cokernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X : C} (P : ProjectivePresentation X) (F : C ⥤ D) [F.Additive]

/-- The native mapped-inclusion kernel is the kernel of the actual coefficient comparison. -/
def leftDefectComparisonKernelIso :
    kernel (F.map (kernel.ι P.f)) ≅ kernel (kernelComparison P.f F) :=
  kernelIsoOfEq (kernelComparison_comp_ι P.f F).symm ≪≫
    kernelCompMono (kernelComparison P.f F) (kernel.ι (F.map P.f))

/-- The kernel identification retains the original native defect inclusion. -/
@[reassoc (attr := simp)]
lemma leftDefectComparisonKernelIso_inclusion :
    (leftDefectComparisonKernelIso P F).hom ≫ kernel.ι (kernelComparison P.f F) =
      kernel.ι (F.map (kernel.ι P.f)) := by
  have h : (kernelCompMono (kernelComparison P.f F) (kernel.ι (F.map P.f))).hom ≫
      kernel.ι (kernelComparison P.f F) =
        kernel.ι (kernelComparison P.f F ≫ kernel.ι (F.map P.f)) := kernel.lift_ι _ _ _
  simp only [leftDefectComparisonKernelIso, Iso.trans_hom, Category.assoc, h,
    kernelIsoOfEq_hom_comp_ι]

/-- The original mapped-inclusion kernel annihilates the actual coefficient comparison. -/
@[reassoc (attr := simp)]
lemma leftDefect_inclusion_comparison_zero :
    kernel.ι (F.map (kernel.ι P.f)) ≫ kernelComparison P.f F = 0 := by
  apply (cancel_mono (kernel.ι (F.map P.f))).mp
  rw [Category.assoc, kernelComparison_comp_ι, kernel.condition, zero_comp]

/-- The actual comparison row uses the original mapped-inclusion kernel as its first object. -/
def coefficientDefectRow : ShortComplex D :=
  ShortComplex.mk (kernel.ι (F.map (kernel.ι P.f))) (kernelComparison P.f F)
    (leftDefect_inclusion_comparison_zero P F)

/-- The first map of the actual comparison row is the native kernel inclusion. -/
instance coefficientDefectRow_mono_f : Mono (coefficientDefectRow P F).f := by
  change Mono (kernel.ι (F.map (kernel.ι P.f)))
  infer_instance

/-- The native kernel identification supplies the actual kernel property of the first map. -/
def coefficientDefectRow_isKernel :
    IsLimit (KernelFork.ofι (coefficientDefectRow P F).f (coefficientDefectRow P F).zero) :=
  kernel.isoKernel (kernelComparison P.f F) (kernel.ι (F.map (kernel.ι P.f)))
    (leftDefectComparisonKernelIso P F) (leftDefectComparisonKernelIso_inclusion P F)

/-- The actual comparison row is exact without assuming preservation of the presentation kernel. -/
lemma coefficientDefectRow_exact : (coefficientDefectRow P F).Exact :=
  ShortComplex.exact_of_f_is_kernel (coefficientDefectRow_isKernel P F)

variable [PreservesFiniteColimits F]

/-- Right exactness supplies the actual last epimorphism of the comparison row. -/
lemma coefficientDefectRow_epi_g : Epi (coefficientDefectRow P F).g :=
  kernelComparison_epi P F

/-- The complete actual coefficient comparison row is short exact. -/
lemma coefficientDefectRow_shortExact : (coefficientDefectRow P F).ShortExact where
  exact := coefficientDefectRow_exact P F
  mono_f := inferInstance
  epi_g := coefficientDefectRow_epi_g P F

/-- The first defect object vanishes exactly when the native kernel comparison stays invertible. -/
lemma leftDefect_isZero_iff_kernelComparison_isIso :
    IsZero (kernel (F.map (kernel.ι P.f))) ↔ IsIso (kernelComparison P.f F) := by
  constructor
  · intro h
    have hι : kernel.ι (F.map (kernel.ι P.f)) = 0 := h.eq_of_src _ _
    have hmono : Mono (F.map (kernel.ι P.f)) := Abelian.mono_of_kernel_ι_eq_zero hι
    exact (kernelComparison_isIso_iff_mapped_inclusion_mono P F).2 hmono
  · intro h
    letI : Mono (F.map (kernel.ι P.f)) :=
      (kernelComparison_isIso_iff_mapped_inclusion_mono P F).1 h
    exact isZero_kernel_of_mono _

/-- The same actual kernel defect detects short exactness of the mapped original presentation. -/
lemma leftDefect_isZero_iff_mapped_kernelSequence_shortExact :
    IsZero (kernel (F.map (kernel.ι P.f))) ↔
      ((ShortComplex.kernelSequence P.f).map F).ShortExact := by
  rw [leftDefect_isZero_iff_kernelComparison_isIso,
    mapped_kernelSequence_shortExact_iff_kernelComparison_isIso]

end CategoryTheory.ProjectivePresentation
