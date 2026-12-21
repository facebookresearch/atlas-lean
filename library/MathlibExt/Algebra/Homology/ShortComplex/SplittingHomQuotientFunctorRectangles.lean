/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientFunctorMaps

/-!
# Source, row and coefficient rectangles

Applying an additive functor commutes with source precomposition, row postcomposition and a
second additive functor on quotient representatives.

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
  {S T : ShortComplex C} (s : S.Splitting) (t : T.Splitting)
  (H : C ⥤ D) [H.Additive] {P Q : C}

/-- Coefficient Hom-quotient maps retain the source-precomposition rectangle.

\(\overline H_{s,Q}(U_u(\xi))=U_{H(u)}(\overline H_{S,P}(\xi))\).

Source: derived here. -/
theorem homQuotientFunctorMap_precomp
    (u : Q ⟶ P) (x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) :
    homQuotientFunctorMap (S := S) H Q (homQuotientPrecomp (S := S) u x) =
      homQuotientPrecomp (S := S.map H) (H.map u)
        (homQuotientFunctorMap (S := S) H P x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientFunctorMap_mk, homQuotientPrecomp_mk,
    homQuotientPrecomp_mk, homQuotientFunctorMap_mk]
  rw [H.map_comp]
  rfl

/-- Coefficient Hom-quotient maps retain the row-map rectangle.

\(\overline H_{t,P}(R_\phi(\xi))=R_{H(\phi)}(\overline H_{S,P}(\xi))\).

Source: derived here. -/
theorem homQuotientFunctorMap_row
    (f : S ⟶ T) (x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) :
    homQuotientFunctorMap (S := T) H P (homQuotientPostcomp f x) =
      homQuotientPostcomp (H.mapShortComplex.map f)
        (homQuotientFunctorMap (S := S) H P x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientFunctorMap_mk, homQuotientPostcomp_mk,
    homQuotientPostcomp_mk, homQuotientFunctorMap_mk]
  change QuotientAddGroup.mk (H.map (x ≫ f.τ₂)) =
    QuotientAddGroup.mk (H.map x ≫ H.map f.τ₂)
  rw [H.map_comp]

/-- Two-stage additive functors retain Hom-quotient mapping order.

\(\overline K_{s_H,H(P)}(\overline H_{S,P}(\xi))=\overline{H\star K}_{s,P}(\xi)\).

Source: derived here. -/
theorem homQuotientFunctorMap_comp
    {E : Type*} [Category* E] [Preadditive E]
    (K : D ⥤ E) [K.Additive]
    (x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) :
    homQuotientFunctorMap (S := S.map H) K (H.obj P)
        (homQuotientFunctorMap (S := S) H P x) =
      homQuotientFunctorMap (S := S) (H ⋙ K) P x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientFunctorMap_mk, homQuotientFunctorMap_mk,
    homQuotientFunctorMap_mk] <;> rfl

end CategoryTheory.ShortComplex.Splitting
