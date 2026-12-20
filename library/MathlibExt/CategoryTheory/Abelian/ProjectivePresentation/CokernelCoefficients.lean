/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.NaturalShortExact

/-!
# Actual coefficient cokernel charts of projective presentations

The original presentation is the native cokernel of its kernel inclusion.
A right exact additive functor preserves this actual cokernel. The mapped
cokernel object is therefore the actual coefficient image of the original
object. Native cokernel maps are natural in presentation rows and in
coefficient transformations. These charts accompany the kernel defect
row without requiring preservation of the presentation kernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X : C} (P : ProjectivePresentation X)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

/-- The original native presentation epimorphism is its actual kernel-inclusion cokernel. -/
def presentationIsCokernel :
    IsColimit (CokernelCofork.ofπ P.f (kernel.condition P.f)) :=
  (ShortComplex.kernelSequence_exact P.f).gIsCokernel

/-- Right exactness preserves that actual original presentation cokernel. -/
def mappedPresentationIsCokernel :
    IsColimit (CokernelCofork.ofπ (F.map P.f)
      (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero]) :
        Cofork (F.map (kernel.ι P.f)) 0) :=
  isColimitCoforkMapOfIsColimit' F (kernel.condition P.f) (presentationIsCokernel P)

/-- Native uniqueness identifies the mapped cokernel with the actual coefficient image object. -/
def mappedPresentationCokernelIso : cokernel (F.map (kernel.ι P.f)) ≅ F.obj X :=
  (cokernelIsCokernel (F.map (kernel.ι P.f))).coconePointUniqueUpToIso
    (mappedPresentationIsCokernel P F)

/-- The actual cokernel chart retains the original mapped presentation epimorphism. -/
@[reassoc (attr := simp)]
lemma mappedPresentationCokernelIso_projection :
    cokernel.π (F.map (kernel.ι P.f)) ≫ (mappedPresentationCokernelIso P F).hom =
      F.map P.f :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

/-- The inverse chart carries the actual mapped presentation map to the native projection. -/
@[reassoc (attr := simp)]
lemma mappedPresentationCokernelIso_inverse_projection :
    F.map P.f ≫ (mappedPresentationCokernelIso P F).inv =
      cokernel.π (F.map (kernel.ι P.f)) := by
  rw [← mappedPresentationCokernelIso_projection P F, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

variable {P} {Y : C} {Q : ProjectivePresentation Y}
  (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence Q.f)

/-- Native cokernel mapping applies the actual presentation-row relation and middle components. -/
def mappedPresentationCokernelMap :
    cokernel (F.map (kernel.ι P.f)) ⟶ cokernel (F.map (kernel.ι Q.f)) :=
  cokernel.map (F.map (kernel.ι P.f)) (F.map (kernel.ι Q.f)) (F.map α.τ₁) (F.map α.τ₂)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg F.map α.comm₁₂)

/-- The native mapped-cokernel map retains the original mapped middle component. -/
@[reassoc (attr := simp)]
lemma mappedPresentationCokernelMap_projection :
    cokernel.π (F.map (kernel.ι P.f)) ≫ mappedPresentationCokernelMap F α =
      F.map α.τ₂ ≫ cokernel.π (F.map (kernel.ι Q.f)) := by
  apply cokernel.π_desc

/-- Actual presentation-row maps commute with the original coefficient object charts. -/
@[reassoc]
lemma mappedPresentationCokernelIso_naturality :
    mappedPresentationCokernelMap F α ≫ (mappedPresentationCokernelIso Q F).hom =
      (mappedPresentationCokernelIso P F).hom ≫ F.map α.τ₃ := by
  apply (cancel_epi (cokernel.π (F.map (kernel.ι P.f)))).mp
  rw [← Category.assoc, mappedPresentationCokernelMap_projection,
    Category.assoc, mappedPresentationCokernelIso_projection,
    ← Category.assoc, mappedPresentationCokernelIso_projection,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg F.map α.comm₂₃.symm

variable (G : C ⥤ D) [G.Additive] [PreservesFiniteColimits G] (τ : F ⟶ G)

/-- An actual coefficient transformation maps the original mapped-presentation cokernel. -/
def mappedPresentationCokernelCoefficientMap :
    cokernel (F.map (kernel.ι P.f)) ⟶ cokernel (G.map (kernel.ι P.f)) :=
  cokernel.map (F.map (kernel.ι P.f)) (G.map (kernel.ι P.f))
    (τ.app (kernel P.f)) (τ.app P.p) (τ.naturality (kernel.ι P.f))

/-- The actual coefficient cokernel map retains the original presentation-object component. -/
@[reassoc (attr := simp)]
lemma mappedPresentationCokernelCoefficientMap_projection :
    cokernel.π (F.map (kernel.ι P.f)) ≫ mappedPresentationCokernelCoefficientMap F G τ =
      τ.app P.p ≫ cokernel.π (G.map (kernel.ι P.f)) := by
  apply cokernel.π_desc

/-- Original coefficient naturality gives the actual mapped-presentation cokernel-chart square. -/
@[reassoc]
lemma mappedPresentationCokernelIso_coefficient_naturality :
    mappedPresentationCokernelCoefficientMap F G τ ≫ (mappedPresentationCokernelIso P G).hom =
      (mappedPresentationCokernelIso P F).hom ≫ τ.app X := by
  apply (cancel_epi (cokernel.π (F.map (kernel.ι P.f)))).mp
  rw [← Category.assoc, mappedPresentationCokernelCoefficientMap_projection,
    Category.assoc, mappedPresentationCokernelIso_projection,
    ← Category.assoc, mappedPresentationCokernelIso_projection]
  exact (τ.naturality P.f).symm

end CategoryTheory.ProjectivePresentation
