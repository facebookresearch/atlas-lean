/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OriginalMonoKernelComparisonCriterion
public import MathlibExt.CategoryTheory.Limits.OriginalEpiCokernelComparisonCriterion
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Actual native comparison criteria under coefficient target reflection

For original mono f and coefficient F:C→D, native kernel comparison invertibility
is equivalent to Mono(Ff). A target functor E:D→K reflecting and preserving
monomorphisms therefore detects the same actual original comparison after F⋙E.
Dually an epi-reflecting/preserving E detects native cokernel comparison on
original epi f. No arbitrary kernel/cokernel preservation or expected model
isomorphism is assumed; the hypotheses concern actual morphism reflection.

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
  (E : D ⥤ K) [E.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y)

/-- **Actual target mono preservation and reflection detect the original kernel comparison.**
For original mono f, exact native criteria identify κF Iso with Mono Ff
and κ_(F⋙E) Iso with Mono E(Ff). Actual E mono preservation/reflection
makes those properties equivalent. No arbitrary kernel preservation of E,F,
expected coefficient comparison chart or target-model isomorphism is assumed.

Source: derived here.
-/
theorem kernelComparison_target_reflection_iff [Mono f] [HasKernel f]
    [E.PreservesMonomorphisms] [E.ReflectsMonomorphisms] :
    IsIso (kernelComparison f (F ⋙ E)) ↔ IsIso (kernelComparison f F) := by
  rw [isIso_kernelComparison_iff_mono_map, isIso_kernelComparison_iff_mono_map]
  constructor
  · intro h
    letI := h
    exact E.mono_of_mono_map inferInstance
  · intro h
    letI := h
    infer_instance

/-- **Actual target epi preservation and reflection detect the original cokernel comparison.**
For original epi f, native κF Iso is equivalent to Epi Ff and native
κ_(F⋙E) Iso to Epi E(Ff). Actual E epi preservation/reflection identifies
them, retaining original cokernel direction. No expected comparison inverse,
coefficient exactness or arbitrary-cokernel preservation premise is supplied.

Source: derived here.
-/
theorem cokernelComparison_target_reflection_iff [Epi f] [HasCokernel f]
    [E.PreservesEpimorphisms] [E.ReflectsEpimorphisms] :
    IsIso (cokernelComparison f (F ⋙ E)) ↔ IsIso (cokernelComparison f F) := by
  rw [isIso_cokernelComparison_iff_epi_map, isIso_cokernelComparison_iff_epi_map]
  constructor
  · intro h
    letI := h
    exact E.epi_of_epi_map inferInstance
  · intro h
    letI := h
    infer_instance

/-- **A faithful mono-preserving target functor detects actual original kernel comparison failure.**
For original mono f, faithfulness of E gives native mono reflection, so the
preceding equivalence applies when E preserves monos. Negating it detects the
same native comparison failure before and after actual target coefficients,
without expected kernel-model or outcome-valued assumptions.

Source: derived here.
-/
theorem not_isIso_kernelComparison_target_faithful_iff [Mono f] [HasKernel f]
    [E.PreservesMonomorphisms] [E.Faithful] :
    ¬ IsIso (kernelComparison f (F ⋙ E)) ↔ ¬ IsIso (kernelComparison f F) :=
  not_congr (kernelComparison_target_reflection_iff F E f)

/-- **A faithful epi-preserving target functor detects actual original cokernel comparison failure.**
For original epi f, native E faithfulness reflects epis and its indicated
preservation gives the comparison equivalence. Negation preserves the actual
failure criterion on original cokernels; no expected nonflat target result
or generalized quotient-model factory is introduced.

Source: derived here.
-/
theorem not_isIso_cokernelComparison_target_faithful_iff [Epi f] [HasCokernel f]
    [E.PreservesEpimorphisms] [E.Faithful] :
    ¬ IsIso (cokernelComparison f (F ⋙ E)) ↔ ¬ IsIso (cokernelComparison f F) :=
  not_congr (cokernelComparison_target_reflection_iff F E f)

end CategoryTheory.Limits
