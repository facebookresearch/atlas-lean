/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationQuotientComparison
public import Mathlib.CategoryTheory.InducedCategory

/-!
# Correction cokernels as a functor of quotient-object maps

Objects carry an actual short-exact presentation with projective middle object.
Morphisms are quotient-object maps, using the native induced category. Projective
lifting gives a canonical contravariant correction-cokernel functor. Its laws use
independence from all presentation lifts, so a morphism does not carry a chosen
lift as extra data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits Opposite

variable (D : Type u) [Category.{v} D] [Abelian D]

/-- The source data are an actual short-exact presentation and its middle-object projectivity. -/
structure PresentationWithProjectiveMiddle where
  /-- The original short complex underlying the presentation. -/
  sequence : ShortComplex D
  /-- The original presentation is short exact. -/
  shortExact : sequence.ShortExact
  /-- Only the middle object is required to be projective. -/
  middleProjective : Projective sequence.X₂

/-- Native induction gives quotient-object morphisms between the actual presentations. -/
abbrev ProjectiveQuotientPresentationCategory :=
  InducedCategory D (fun P : PresentationWithProjectiveMiddle D => P.sequence.X₃)

variable {D} {U V : D} (B : U ⟶ V)

/-- The correction cokernel is a canonical contravariant functor of quotient-object morphisms. -/
def projectivePresentationCorrectionFunctor :
    (ProjectiveQuotientPresentationCategory D)ᵒᵖ ⥤ ModuleCat.{v} ℤ where
  obj P := cokernel (P.unop.sequence.presentationCorrectionMap B)
  map {P Q} f := by
    letI : Projective Q.unop.sequence.X₂ := Q.unop.middleProjective
    exact projectivePresentationQuotientPullback B P.unop.shortExact f.unop.hom
  map_id P := by
    letI : Projective P.unop.sequence.X₂ := P.unop.middleProjective
    change projectivePresentationQuotientPullback B P.unop.shortExact
      (𝟙 P.unop.sequence.X₃) = 𝟙 _
    exact projectivePresentationQuotientPullback_id B P.unop.shortExact
  map_comp {P Q T} f g := by
    letI : Projective T.unop.sequence.X₂ := T.unop.middleProjective
    letI : Projective Q.unop.sequence.X₂ := Q.unop.middleProjective
    change projectivePresentationQuotientPullback B P.unop.shortExact
        (g.unop.hom ≫ f.unop.hom) =
      projectivePresentationQuotientPullback B P.unop.shortExact f.unop.hom ≫
        projectivePresentationQuotientPullback B Q.unop.shortExact g.unop.hom
    exact projectivePresentationQuotientPullback_comp B Q.unop.shortExact
      P.unop.shortExact g.unop.hom f.unop.hom

/-- On every morphism, the functor uses only its original quotient-object map. -/
theorem projectivePresentationCorrectionFunctor_map
    {P Q : ProjectiveQuotientPresentationCategory D} (q : P.sequence.X₃ ⟶ Q.sequence.X₃) :
    letI : Projective P.sequence.X₂ := P.middleProjective
    (projectivePresentationCorrectionFunctor B).map
        (InducedCategory.homMk q).op =
      projectivePresentationQuotientPullback B Q.shortExact q := by
  letI : Projective P.sequence.X₂ := P.middleProjective
  rfl

/-- An isomorphism of quotient objects induces the functor's obstruction isomorphism. -/
def projectivePresentationCorrectionFunctor_iso
    (P Q : ProjectiveQuotientPresentationCategory D) (e : P.sequence.X₃ ≅ Q.sequence.X₃) :
    cokernel (Q.sequence.presentationCorrectionMap B) ≅
      cokernel (P.sequence.presentationCorrectionMap B) :=
  (projectivePresentationCorrectionFunctor B).mapIso
    (InducedCategory.isoMk e).symm.op

end CategoryTheory.ShortComplex
