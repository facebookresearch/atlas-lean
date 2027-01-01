/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientRelations
public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomFunctorNaturality

/-!
# Additive functors and endpoint Hom quotients

The mapped Hom quotient reader sends a functor image of a class to the functor image of
its endpoint. Faithfulness reflects representative equality because it reflects equality of
the endpoint maps. Additivity of H is used only where s_H appears: representative equality is
retained and reflected by any (faithful) functor, and the first-image criterion needs only
preservation of zero morphisms.

Let C be preadditive and let S₁ → S₂ → S₃ be a short complex with splitting s.
Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. Composition x⋆y means y∘x.
For a source P, set Q_S(P)=Hom(P,S₂)/ker(x↦x⋆g). The splitting identifies
this group with Hom(P,S₃) by ε_{s,P}([x])=x⋆g.


For u : Q → P write U_u([x])=[u⋆x]. For a row morphism φ : S → T write R_φ([x])=[x⋆φ₂]. An
additive functor H gives a splitting s_H of H(S) and functor map H̄([x])=[H(x)]. A
natural transformation a : H → K gives ā_{s,P}([x])=[x⋆a_{S₂}] on morphisms whose source lies in
the target category. The symbols in each statement use its displayed categories, objects and
local conditions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} (s : S.Splitting) (H : C ⥤ D) [H.Additive] (P : C)

omit [H.Additive] in
/-- Functor maps retain Hom-quotient representative equality.

\([x]=[y]\Longrightarrow[H(x)]=[H(y)]\).

This holds for every functor H; additivity is not needed. The additive case is a special case.

Source: derived here. -/
theorem homQuotient_map_respects
    (x y : P ⟶ S.X₂)
    (h : (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) =
      QuotientAddGroup.mk y) :
    (QuotientAddGroup.mk (H.map x) :
      (H.obj P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp (H.obj P) (H.map S.g))).ker) =
      QuotientAddGroup.mk (H.map y) := by
  have he := (homQuotient_mk_eq_iff (S := S) x y).mp h
  apply (QuotientAddGroup.kerLift_injective
    (Preadditive.rightComp (H.obj P) (H.map S.g)))
  change H.map x ≫ H.map S.g = H.map y ≫ H.map S.g
  simpa only [H.map_comp] using congrArg H.map he

/-- The functor-mapped quotient reader retains the morphism to the third object.

\(\epsilon_{s_H,H(P)}([H(x)])=H(\epsilon_{s,P}([x]))\).

Source: derived here. -/
theorem homQuotient_map_reader (x : P ⟶ S.X₂) :
    homQuotientEquiv (s.map H) (H.obj P)
        (QuotientAddGroup.mk (H.map x) :
          (H.obj P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp (H.obj P) (H.map S.g))).ker) =
      H.map (homQuotientEquiv s P
        (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker)) := by
  rw [homQuotientEquiv_mk, homQuotientEquiv_mk]
  exact (H.map_comp _ _).symm

/-- Additive functor mapping retains the section representative of every endpoint.

\(\epsilon_{s_H,H(P)}^{-1}(H(x))=[H(x\star\sigma)]\).

Source: derived here. -/
theorem homQuotient_map_section (x : P ⟶ S.X₃) :
    (homQuotientEquiv (s.map H) (H.obj P)).symm (H.map x) =
      (QuotientAddGroup.mk (H.map (x ≫ s.s)) :
        (H.obj P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp (H.obj P) (H.map S.g))).ker) := by
  rw [homQuotientEquiv_symm, H.map_comp] <;> rfl

omit [H.Additive] in
/-- Faithful functors reflect Hom quotient representative equality.

\([H(x)]=[H(y)]\Longleftrightarrow[x]=[y]\quad\text{if }H\text{ is faithful}\).

This holds for every faithful functor H; additivity is not needed. The additive case is a
special case.

Source: derived here. -/
theorem homQuotient_map_eq_iff [H.Faithful]
    (x y : P ⟶ S.X₂) :
    (QuotientAddGroup.mk (H.map x) :
      (H.obj P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp (H.obj P) (H.map S.g))).ker) =
        QuotientAddGroup.mk (H.map y) ↔
      (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) =
        QuotientAddGroup.mk y := by
  refine Iff.trans (QuotientAddGroup.kerLift_injective
    (Preadditive.rightComp (H.obj P) (H.map S.g))).eq_iff.symm ?_
  refine Iff.trans ?_ (homQuotient_mk_eq_iff (S := S) x y).symm
  change H.map x ≫ H.map S.g = H.map y ≫ H.map S.g ↔ x ≫ S.g = y ≫ S.g
  rw [← H.map_comp, ← H.map_comp]
  exact Functor.map_injective_iff H _ _

omit [H.Additive] in
include s in
/-- The quotient reader detects first-map image membership after a faithful functor that
preserves zero morphisms.

\(H(x)\star H(g)=0\Longleftrightarrow\exists a,\ a\star f=x\quad\text{if }H\text{ is
faithful and preserves zero morphisms}\).

Additivity is not needed, only preservation of zero morphisms; additive functors are the special
case.

Source: derived here. -/
theorem hom_first_image_map_iff [H.PreservesZeroMorphisms] [H.Faithful] (x : P ⟶ S.X₂) :
    H.map x ≫ H.map S.g = 0 ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x := by
  calc
    H.map x ≫ H.map S.g = 0 ↔ x ≫ S.g = 0 := by
      rw [← H.map_comp, ← H.map_zero]
      exact Functor.map_injective_iff H _ _
    _ ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x := comp_g_eq_zero_iff_exists_comp_f s P x


end CategoryTheory.ShortComplex.Splitting
