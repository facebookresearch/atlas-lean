/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientFunctorRectangles

/-!
# Natural transformations on endpoint Hom quotients

A natural transformation between additive functors gives a morphism of the mapped rows. Its
middle component descends to the quotient and its last component describes the endpoint
action. Naturality relates mapped morphisms from the category.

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
  {S : ShortComplex C} (s : S.Splitting) {H K : C ⥤ D} [H.Additive] [K.Additive]
  (a : H ⟶ K) (P : D)

/-- Coefficient row naturality gives the fixed-source Hom quotient map.

\(\overline a_{S,P}:Q_{H(S)}(P)\longrightarrow Q_{K(S)}(P),\quad[x]\longmapsto[x\star
a_{S_2}]\).

Source: derived here. -/
abbrev homQuotientNatTrans :
    (P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp P (H.map S.g))).ker →+
      (P ⟶ K.obj S.X₂) ⧸ ((Preadditive.rightComp P (K.map S.g))).ker :=
  homQuotientPostcomp (S.mapNatTrans a)

/-- The natural-transformation quotient map retains its natural component.

\(\overline a_{S,P}([x])=[x\star a_{S_2}]\).

Source: derived here. -/
theorem homQuotientNatTrans_mk (x : P ⟶ H.obj S.X₂) :
    homQuotientNatTrans (S := S) a P (QuotientAddGroup.mk x) =
      (QuotientAddGroup.mk (x ≫ a.app S.X₂) :
        (P ⟶ K.obj S.X₂) ⧸ ((Preadditive.rightComp P (K.map S.g))).ker) := rfl

/-- Quotient readers retain the last endpoint scalar component.

\(\epsilon_{s_K,P}(\overline a_{S,P}(\xi))=\epsilon_{s_H,P}(\xi)\star a_{S_3}\).

Source: derived here. -/
theorem homQuotientNatTrans_reader
    (x : (P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp P (H.map S.g))).ker) :
    homQuotientEquiv (s.map K) P
        (homQuotientNatTrans (S := S) a P x) =
      homQuotientEquiv (s.map H) P x ≫ a.app S.X₃ := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientNatTrans_mk,
    homQuotientEquiv_mk, homQuotientEquiv_mk]
  change (x ≫ a.app S.X₂) ≫ K.map S.g = (x ≫ H.map S.g) ≫ a.app S.X₃
  rw [Category.assoc, ← a.naturality S.g, Category.assoc]

/-- Source precomposition retains the fixed-source natural-transformation quotient square.

\(U_u(\overline a_{S,P}(\xi))=\overline a_{s,Q}(U_u(\xi))\).

Source: derived here. -/
theorem homQuotientNatTrans_precomp
    {Q : D} (u : Q ⟶ P)
    (x : (P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp P (H.map S.g))).ker) :
    homQuotientPrecomp (S := S.map K) u
        (homQuotientNatTrans (S := S) a P x) =
      homQuotientNatTrans (S := S) a Q
        (homQuotientPrecomp (S := S.map H) u x) := by
  exact homQuotient_precomp_postcomp_rectangle (S := S.map H) (T := S.map K) u
    (S.mapNatTrans a) x

/-- Points retain the mixed natural-transformation and source-component quotient square.

\(\overline a_{s,H(Q)}([H(x)])=U_{a_Q}([K(x)])\).

Source: derived here. -/
theorem homQuotientNatTrans_map
    (Q : C) (x : Q ⟶ S.X₂) :
    homQuotientNatTrans (S := S) a (H.obj Q)
        (QuotientAddGroup.mk (H.map x) :
          (H.obj Q ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp (H.obj Q) (H.map S.g))).ker) =
      homQuotientPrecomp (S := S.map K) (a.app Q)
        (QuotientAddGroup.mk (K.map x) :
          (K.obj Q ⟶ K.obj S.X₂) ⧸ ((Preadditive.rightComp (K.obj Q) (K.map S.g))).ker) := by
  rw [homQuotientNatTrans_mk, homQuotientPrecomp_mk]
  exact congrArg QuotientAddGroup.mk (a.naturality x)

end CategoryTheory.ShortComplex.Splitting
