/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.ChangeOfPresentation

/-!
# The native enough-projectives family and its actual coefficient defect

Enough projectives supplies the original native presentation objects and
epimorphisms. These data instantiate the already constructed defect functor.
The actual presentation-change isomorphism identifies it with the functor
of any other native family; there is no chosen-model comparison assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughProjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- The existing native enough-projectives objects form an actual native presentation family. -/
def canonicalFamily (X : C) : ProjectivePresentation X where
  p := Projective.over X
  f := Projective.π X

/-- The canonical family retains the native original projective object. -/
@[simp]
lemma canonicalFamily_p (X : C) : (canonicalFamily X).p = Projective.over X := rfl

/-- The canonical family retains the native original presentation epimorphism. -/
@[simp]
lemma canonicalFamily_f (X : C) : (canonicalFamily X).f = Projective.π X := rfl

/-- Any actual presentation family has the canonical family's coefficient defect functor. -/
def canonicalCoefficientDefectIso (P : ∀ X : C, ProjectivePresentation X)
    (F : C ⥤ D) [F.Additive] :
    coefficientDefectFunctor P F ≅ coefficientDefectFunctor (canonicalFamily (C := C)) F :=
  coefficientDefectChangePresentation P (canonicalFamily (C := C)) F

end CategoryTheory.ProjectivePresentation
