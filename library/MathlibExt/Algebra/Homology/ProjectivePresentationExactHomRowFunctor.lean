/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationQuotientElementLaws
public import MathlibExt.Algebra.Homology.ProjectivePresentationQuotientCategory

/-!
# Complete exact Hom rows are functorial in quotient morphisms

The quotient-object map acts by precomposition on both lift-domain terms and
by the canonical projective-presentation map on the correction cokernel. Their
three naturality squares give a contravariant functor of exact short complexes
on the native induced category of actual projective presentations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  {S T W : ShortComplex D} {U V : D} (B : U ⟶ V)

/-- The identity quotient map gives the identity of the entire Hom obstruction row. -/
theorem projectivePresentationQuotientRowMap_id [Projective S.X₂] (hS : S.ShortExact) :
    projectivePresentationQuotientRowMap B hS hS (𝟙 S.X₃) = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    ext x
    change 𝟙 _ ≫ x = x
    rw [Category.id_comp]
  · apply ModuleCat.hom_ext
    ext x
    apply Subtype.ext
    change 𝟙 _ ≫ x.val = x.val
    rw [Category.id_comp]
  · exact projectivePresentationQuotientPullback_id B hS

/-- Composing quotient maps reverses composition of the complete exact Hom rows. -/
theorem projectivePresentationQuotientRowMap_comp
    [Projective S.X₂] [Projective T.X₂] [Projective W.X₂]
    (hS : S.ShortExact) (hT : T.ShortExact) (hW : W.ShortExact)
    (q : S.X₃ ⟶ T.X₃) (r : T.X₃ ⟶ W.X₃) :
    projectivePresentationQuotientRowMap B hS hW (q ≫ r) =
      projectivePresentationQuotientRowMap B hT hW r ≫
        projectivePresentationQuotientRowMap B hS hT q := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    ext x
    change (q ≫ r) ≫ x = q ≫ (r ≫ x)
    rw [Category.assoc]
  · apply ModuleCat.hom_ext
    ext x
    apply Subtype.ext
    change (q ≫ r) ≫ x.val = q ≫ (r ≫ x.val)
    rw [Category.assoc]
  · exact projectivePresentationQuotientPullback_comp B hT hW q r

/-- The complete exact Hom row is a contravariant functor of arbitrary quotient maps. -/
def projectivePresentationExactHomRowFunctor :
    (ProjectiveQuotientPresentationCategory D)ᵒᵖ ⥤ ShortComplex (ModuleCat.{v} ℤ) where
  obj P := by
    letI : Projective P.unop.sequence.X₂ := P.unop.middleProjective
    exact P.unop.sequence.presentationLiftObstructionRow B P.unop.shortExact
  map {P Q} f := by
    letI : Projective P.unop.sequence.X₂ := P.unop.middleProjective
    letI : Projective Q.unop.sequence.X₂ := Q.unop.middleProjective
    exact projectivePresentationQuotientRowMap B Q.unop.shortExact P.unop.shortExact f.unop.hom
  map_id P := by
    letI : Projective P.unop.sequence.X₂ := P.unop.middleProjective
    change projectivePresentationQuotientRowMap B P.unop.shortExact P.unop.shortExact
      (𝟙 P.unop.sequence.X₃) = 𝟙 _
    exact projectivePresentationQuotientRowMap_id B P.unop.shortExact
  map_comp {P Q T} f g := by
    letI : Projective P.unop.sequence.X₂ := P.unop.middleProjective
    letI : Projective Q.unop.sequence.X₂ := Q.unop.middleProjective
    letI : Projective T.unop.sequence.X₂ := T.unop.middleProjective
    change projectivePresentationQuotientRowMap B T.unop.shortExact P.unop.shortExact
        (g.unop.hom ≫ f.unop.hom) =
      projectivePresentationQuotientRowMap B Q.unop.shortExact P.unop.shortExact f.unop.hom ≫
        projectivePresentationQuotientRowMap B T.unop.shortExact Q.unop.shortExact g.unop.hom
    exact projectivePresentationQuotientRowMap_comp B T.unop.shortExact Q.unop.shortExact
      P.unop.shortExact g.unop.hom f.unop.hom

/-- Every object of the quotient-morphism row functor is exact by its actual presentation. -/
theorem projectivePresentationExactHomRowFunctor_exact
    (P : (ProjectiveQuotientPresentationCategory D)ᵒᵖ) :
    ((projectivePresentationExactHomRowFunctor B).obj P).Exact := by
  letI : Projective P.unop.sequence.X₂ := P.unop.middleProjective
  exact P.unop.sequence.presentationLiftObstructionRow_exact B P.unop.shortExact

end CategoryTheory.ShortComplex
