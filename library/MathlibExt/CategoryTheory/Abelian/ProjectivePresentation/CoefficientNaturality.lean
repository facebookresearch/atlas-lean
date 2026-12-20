/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.DefectFunctor

/-!
# Coefficient naturality of the actual presentation defect functor

An arbitrary natural transformation of additive functors maps the native
mapped-inclusion kernels through its actual components. Naturality on the
original relation map proves that these maps form a transformation of the
actual defect functors. Neither coefficient exactness nor invertibility of
the transformation is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X : C} (P : ProjectivePresentation X)
  (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G)

/-- The actual coefficient components map the native mapped-inclusion kernels. -/
def leftDefectCoefficientMap :
    kernel (F.map (kernel.ι P.f)) ⟶ kernel (G.map (kernel.ι P.f)) :=
  kernel.map (F.map (kernel.ι P.f)) (G.map (kernel.ι P.f))
    (τ.app (kernel P.f)) (τ.app P.p) (τ.naturality (kernel.ι P.f))

/-- The coefficient kernel map retains the original component on the native relation object. -/
@[reassoc (attr := simp)]
lemma leftDefectCoefficientMap_inclusion :
    leftDefectCoefficientMap P F G τ ≫ kernel.ι (G.map (kernel.ι P.f)) =
      kernel.ι (F.map (kernel.ι P.f)) ≫ τ.app (kernel P.f) :=
  kernel.lift_ι _ _ _

variable {P} {Y : C} {Q : ProjectivePresentation Y}

/-- Actual presentation-row maps commute with arbitrary coefficient transformations. -/
@[reassoc]
lemma leftDefectCoefficientMap_naturality
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence Q.f) :
    leftDefectMap F α ≫ leftDefectCoefficientMap Q F G τ =
      leftDefectCoefficientMap P F G τ ≫ leftDefectMap G α := by
  apply (cancel_mono (kernel.ι (G.map (kernel.ι Q.f)))).mp
  simp only [Category.assoc, leftDefectCoefficientMap_inclusion,
    leftDefectMap_inclusion, leftDefectMap_inclusion_assoc,
    leftDefectCoefficientMap_inclusion_assoc]
  rw [τ.naturality α.τ₁]

variable (A : ∀ X : C, ProjectivePresentation X)

/-- The actual coefficient kernel maps form a transformation of native presentation defects. -/
def coefficientDefectNatTrans : coefficientDefectFunctor A F ⟶ coefficientDefectFunctor A G where
  app X := leftDefectCoefficientMap (A X) F G τ
  naturality {X Y} f :=
    leftDefectCoefficientMap_naturality F G τ (presentationRowMap (A X) (A Y) f)

/-- Each transformation component is the original actual coefficient kernel map. -/
@[simp]
lemma coefficientDefectNatTrans_app (X : C) :
    (coefficientDefectNatTrans F G τ A).app X = leftDefectCoefficientMap (A X) F G τ := rfl

/-- Identity coefficients act identically on each original native presentation defect. -/
@[simp]
lemma coefficientDefectNatTrans_id :
    coefficientDefectNatTrans F F (𝟙 F) A = 𝟙 (coefficientDefectFunctor A F) := by
  apply NatTrans.ext
  intro X
  apply (cancel_mono (kernel.ι (F.map (kernel.ι (A X).f)))).mp
  simp only [coefficientDefectNatTrans_app, leftDefectCoefficientMap_inclusion,
    NatTrans.id_app, Category.comp_id, Category.id_comp]

variable (H : C ⥤ D) [H.Additive] (σ : G ⟶ H)

/-- Actual coefficient composition gives composition of the presentation defect transformations. -/
@[reassoc]
lemma coefficientDefectNatTrans_comp :
    coefficientDefectNatTrans F H (τ ≫ σ) A =
      coefficientDefectNatTrans F G τ A ≫ coefficientDefectNatTrans G H σ A := by
  apply NatTrans.ext
  intro X
  apply (cancel_mono (kernel.ι (H.map (kernel.ι (A X).f)))).mp
  simp only [NatTrans.comp_app, coefficientDefectNatTrans_app, Category.assoc,
    leftDefectCoefficientMap_inclusion, leftDefectCoefficientMap_inclusion_assoc]

end CategoryTheory.ProjectivePresentation
