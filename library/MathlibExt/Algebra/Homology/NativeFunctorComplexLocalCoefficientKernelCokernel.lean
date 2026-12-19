/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexAssemblyKernelCokernel
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Actual local coefficient diagrams earn kernel and cokernel transport

The coefficient need only preserve the particular original component
kernel or cokernel diagram in each degree and diagram object. Native
complex evaluation and functor-category evaluation assemble those
original local witnesses. Native comparison isomorphisms therefore
apply to this original family map, without global preservation or an
expected comparison-isomorphism premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} {c : ComplexShape ι}
  (H : D ⥤ E) [H.Additive]

/-- Original local complex evaluation witnesses assemble the one native limit diagram. -/
private theorem mapComplex_preserves_original_limit
    (F : WalkingParallelPair ⥤ HomologicalComplex D c)
    (h : ∀ i : ι, PreservesLimit F (H.mapHomologicalComplex c ⋙ eval E c i)) :
    PreservesLimit F (H.mapHomologicalComplex c) := by
  refine ⟨fun {s} hs => ⟨?_⟩⟩
  apply isLimitOfEval (F ⋙ H.mapHomologicalComplex c)
  intro i
  letI := h i
  exact isLimitOfPreserves (H.mapHomologicalComplex c ⋙ eval E c i) hs

/-- Original local complex evaluation witnesses assemble the one native colimit diagram. -/
private theorem mapComplex_preserves_original_colimit
    (F : WalkingParallelPair ⥤ HomologicalComplex D c)
    (h : ∀ i : ι, PreservesColimit F (H.mapHomologicalComplex c ⋙ eval E c i)) :
    PreservesColimit F (H.mapHomologicalComplex c) := by
  refine ⟨fun {s} hs => ⟨?_⟩⟩
  apply isColimitOfEval (F ⋙ H.mapHomologicalComplex c)
  intro i
  letI := h i
  exact isColimitOfPreserves (H.mapHomologicalComplex c ⋙ eval E c i) hs

variable {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G)

local notation "R" => (Functor.whiskeringRight J
  (HomologicalComplex D c) (HomologicalComplex E c)).obj (H.mapHomologicalComplex c)

/--
Actual original component kernel diagrams earn preservation of the
particular family kernel diagram.
-/
theorem coefficient_preserves_original_family_kernel
    (h : ∀ j : J, ∀ i : ι, PreservesLimit
      (parallelPair ((a.app j).f i) 0) H) :
    PreservesLimit (parallelPair a 0) R := by
  apply preservesLimit_of_evaluation R (parallelPair a 0)
  intro j
  letI : PreservesLimit (parallelPair (a.app j) 0) (H.mapHomologicalComplex c) := by
    apply mapComplex_preserves_original_limit H
    intro i
    letI := h j i
    change PreservesLimit (parallelPair (a.app j) 0) (eval D c i ⋙ H)
    infer_instance
  change PreservesLimit (parallelPair a 0)
    ((evaluation J (HomologicalComplex D c)).obj j ⋙ H.mapHomologicalComplex c)
  infer_instance

/--
Actual original component cokernel diagrams earn preservation of the
particular family cokernel diagram.
-/
theorem coefficient_preserves_original_family_cokernel
    (h : ∀ j : J, ∀ i : ι, PreservesColimit
      (parallelPair ((a.app j).f i) 0) H) :
    PreservesColimit (parallelPair a 0) R := by
  apply preservesColimit_of_evaluation R (parallelPair a 0)
  intro j
  letI : PreservesColimit (parallelPair (a.app j) 0) (H.mapHomologicalComplex c) := by
    apply mapComplex_preserves_original_colimit H
    intro i
    letI := h j i
    change PreservesColimit (parallelPair (a.app j) 0) (eval D c i ⋙ H)
    infer_instance
  change PreservesColimit (parallelPair a 0)
    ((evaluation J (HomologicalComplex D c)).obj j ⋙ H.mapHomologicalComplex c)
  infer_instance

/-- Actual original component kernel witnesses give the native coefficient-family kernel chart. -/
def coefficientOriginalFamilyKernelIso
    (h : ∀ j : J, ∀ i : ι, PreservesLimit
      (parallelPair ((a.app j).f i) 0) H) :
    R.obj (kernel a) ≅ kernel (R.map a) := by
  letI := coefficient_preserves_original_family_kernel H a h
  exact PreservesKernel.iso R a

/-- Actual original component cokernel witnesses give the native coefficient-family
cokernel chart. -/
def coefficientOriginalFamilyCokernelIso
    (h : ∀ j : J, ∀ i : ι, PreservesColimit
      (parallelPair ((a.app j).f i) 0) H) :
    R.obj (cokernel a) ≅ cokernel (R.map a) := by
  letI := coefficient_preserves_original_family_cokernel H a h
  exact PreservesCokernel.iso R a

/-- The original local coefficient-family kernel chart retains its actual native inclusion. -/
theorem coefficientOriginalFamilyKernelIso_hom_ι
    (h : ∀ j : J, ∀ i : ι, PreservesLimit
      (parallelPair ((a.app j).f i) 0) H) :
    (coefficientOriginalFamilyKernelIso H a h).hom ≫ kernel.ι (R.map a) =
      R.map (kernel.ι a) := by
  letI := coefficient_preserves_original_family_kernel H a h
  rw [show (coefficientOriginalFamilyKernelIso H a h).hom = kernelComparison a R from
    PreservesKernel.iso_hom R a]
  exact kernelComparison_comp_ι a R

/-- The original local coefficient-family cokernel chart retains its actual native projection. -/
theorem coefficientOriginalFamilyCokernelIso_π_hom
    (h : ∀ j : J, ∀ i : ι, PreservesColimit
      (parallelPair ((a.app j).f i) 0) H) :
    R.map (cokernel.π a) ≫ (coefficientOriginalFamilyCokernelIso H a h).hom =
      cokernel.π (R.map a) := by
  letI := coefficient_preserves_original_family_cokernel H a h
  exact PreservesCokernel.π_iso_hom R a

end HomologicalComplex
