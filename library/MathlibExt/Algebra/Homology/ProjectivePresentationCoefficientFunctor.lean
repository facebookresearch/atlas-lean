/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProjectivePresentationQuotientCategory
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Coefficients with earned projective-presentation data

An additive left adjoint preserving finite limits sends actual short-exact
presentations to short-exact presentations. An adjunction whose right adjoint
preserves epimorphisms earns projectivity of each mapped middle object. These
facts give the coefficient functor on the native quotient-morphism category;
no mapped projectivity or mapped short-exact outcome is supplied separately.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  (G : D ⥤ C) [G.PreservesEpimorphisms] (adj : F ⊣ G)

/-- The coefficient functor earns the two required presentation properties from native
hypotheses. -/
def projectivePresentationCoefficientObject (P : PresentationWithProjectiveMiddle C) :
    PresentationWithProjectiveMiddle D where
  sequence := P.sequence.map F
  shortExact := by
    letI : F.IsLeftAdjoint := ⟨G, ⟨adj⟩⟩
    exact P.shortExact.map_of_exact F
  middleProjective := adj.map_projective P.sequence.X₂ P.middleProjective

/-- The mapped quotient object is the original coefficient image. -/
@[simp]
theorem projectivePresentationCoefficientObject_quotient
    (P : PresentationWithProjectiveMiddle C) :
    (projectivePresentationCoefficientObject F G adj P).sequence.X₃ =
      F.obj P.sequence.X₃ := rfl

/-- Coefficients give a functor of quotient maps with independently sized source and
target worlds. -/
def projectivePresentationCoefficientFunctor :
    ProjectiveQuotientPresentationCategory C ⥤ ProjectiveQuotientPresentationCategory D where
  obj P := projectivePresentationCoefficientObject F G adj P
  map q := InducedCategory.homMk (F.map q.hom)
  map_id P := by
    apply InducedCategory.hom_ext
    exact F.map_id P.sequence.X₃
  map_comp q r := by
    apply InducedCategory.hom_ext
    exact F.map_comp q.hom r.hom

/-- Every quotient morphism is mapped by the original coefficient functor. -/
@[simp]
theorem projectivePresentationCoefficientFunctor_map_hom
    {P Q : ProjectiveQuotientPresentationCategory C} (q : P ⟶ Q) :
    ((projectivePresentationCoefficientFunctor F G adj).map q).hom = F.map q.hom := rfl

end CategoryTheory.ShortComplex
