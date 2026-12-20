/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.KernelDefect
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.CoefficientNaturality

/-!
# Naturality of actual short exact coefficient comparison rows

Every native presentation-row morphism maps the actual defect row through
its original relation and middle components. An arbitrary coefficient
transformation has a corresponding row morphism through its actual object
components. The squares are native kernel inclusion characteristics and
the original coefficient naturality squares. Right exactness is needed
only for the short exactness conclusions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X Y : C} {P : ProjectivePresentation X} {Q : ProjectivePresentation Y}
  (F : C ⥤ D) [F.Additive]
  (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence Q.f)

/-- Native kernel mapping gives the actual comparison target map of a specified row morphism. -/
def mappedPresentationKernelMap : kernel (F.map P.f) ⟶ kernel (F.map Q.f) :=
  kernel.map (F.map P.f) (F.map Q.f) (F.map α.τ₂) (F.map α.τ₃)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg F.map α.comm₂₃)

/-- The mapped presentation-kernel map retains its original mapped middle component. -/
@[reassoc (attr := simp)]
lemma mappedPresentationKernelMap_inclusion :
    mappedPresentationKernelMap F α ≫ kernel.ι (F.map Q.f) =
      kernel.ι (F.map P.f) ≫ F.map α.τ₂ :=
  kernel.lift_ι _ _ _

/-- Actual presentation-row maps commute with the original native coefficient comparison. -/
@[reassoc]
lemma kernelComparison_row_naturality :
    kernelComparison P.f F ≫ mappedPresentationKernelMap F α =
      F.map α.τ₁ ≫ kernelComparison Q.f F := by
  apply (cancel_mono (kernel.ι (F.map Q.f))).mp
  rw [Category.assoc, mappedPresentationKernelMap_inclusion,
    ← Category.assoc, kernelComparison_comp_ι, Category.assoc,
    kernelComparison_comp_ι, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg F.map α.comm₁₂

/-- The actual presentation-row morphism maps all three objects of the coefficient defect row. -/
def coefficientDefectRowMap : coefficientDefectRow P F ⟶ coefficientDefectRow Q F where
  τ₁ := leftDefectMap F α
  τ₂ := F.map α.τ₁
  τ₃ := mappedPresentationKernelMap F α
  comm₁₂ := (leftDefectMap_inclusion F α).symm
  comm₂₃ := kernelComparison_row_naturality F α

/-- The first component of the actual comparison-row map is its original native defect map. -/
@[simp]
lemma coefficientDefectRowMap_τ₁ :
    (coefficientDefectRowMap F α).τ₁ = leftDefectMap F α := rfl

/-- The middle component is the original mapped relation morphism. -/
@[simp]
lemma coefficientDefectRowMap_τ₂ : (coefficientDefectRowMap F α).τ₂ = F.map α.τ₁ := rfl

variable {P} (G : C ⥤ D) [G.Additive] (τ : F ⟶ G)

/-- The actual coefficient transformation maps the original mapped presentation kernels. -/
def presentationKernelCoefficientMap : kernel (F.map P.f) ⟶ kernel (G.map P.f) :=
  kernel.map (F.map P.f) (G.map P.f) (τ.app P.p) (τ.app X) (τ.naturality P.f)

/-- The coefficient map of presentation kernels retains the original middle-object component. -/
@[reassoc (attr := simp)]
lemma presentationKernelCoefficientMap_inclusion :
    presentationKernelCoefficientMap F G τ ≫ kernel.ι (G.map P.f) =
      kernel.ι (F.map P.f) ≫ τ.app P.p :=
  kernel.lift_ι _ _ _

/-- Native kernel comparisons commute with the original coefficient transformation. -/
@[reassoc]
lemma kernelComparison_coefficient_naturality :
    kernelComparison P.f F ≫ presentationKernelCoefficientMap F G τ =
      τ.app (kernel P.f) ≫ kernelComparison P.f G := by
  apply (cancel_mono (kernel.ι (G.map P.f))).mp
  rw [Category.assoc, presentationKernelCoefficientMap_inclusion,
    ← Category.assoc, kernelComparison_comp_ι, Category.assoc, kernelComparison_comp_ι]
  exact τ.naturality (kernel.ι P.f)

/-- The three actual coefficient components form a morphism of the original comparison rows. -/
def coefficientDefectRowCoefficientMap : coefficientDefectRow P F ⟶ coefficientDefectRow P G where
  τ₁ := leftDefectCoefficientMap P F G τ
  τ₂ := τ.app (kernel P.f)
  τ₃ := presentationKernelCoefficientMap F G τ
  comm₁₂ := (leftDefectCoefficientMap_inclusion P F G τ).symm
  comm₂₃ := kernelComparison_coefficient_naturality F G τ

end CategoryTheory.ProjectivePresentation
