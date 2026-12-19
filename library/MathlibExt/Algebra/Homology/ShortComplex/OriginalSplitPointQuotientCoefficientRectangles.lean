/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointCoefficientQuotientMaps

/-!
# Source, row and coefficient rectangles

Applying an additive functor commutes with source precomposition, row postcomposition and a
second additive functor on quotient representatives.

Let C be preadditive with a zero object, S₁ → S₂ → S₃ a short complex with splitting s, and P
a source object. Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. The symbol x⋆y denotes diagrammatic composition (first x, then y),
matching Lean `x ≫ y`. Put G_{s,P}(x)=x⋆g and Q_s(P)=Hom(P,S₂)/ker G_{s,P}, with class [x]
and endpoint reader ε_{s,P}([x])=x⋆g. This is an endpoint Hom quotient; the homology of the
split row is zero.

For u : Q → P write U_u([x])=[u⋆x]. For a row morphism φ : S → T write R_φ([x])=[x⋆φ₂]. An
additive functor H gives a splitting s_H of H(S) and coefficient map H̄([x])=[H(x)]. A
natural transformation a : H → K gives ā_{s,P}([x])=[x⋆a_{S₂}] on points whose source lies in
the target category. The symbols in each statement use its displayed categories, objects and
local conditions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {S T : ShortComplex C} (s : S.Splitting) (t : T.Splitting)
  (H : C ⥤ D) [H.Additive] {P Q : C}

/-- Coefficient point-quotient maps retain the source-precomposition rectangle.

\(\overline H_{s,Q}(U_u(\xi))=U_{H(u)}(\overline H_{s,P}(\xi))\).

Source: derived here. -/
theorem originalPointQuotientCoefficientMap_source
    (u : Q ⟶ P) (x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) :
    originalPointQuotientCoefficientMap s H Q (originalPointQuotientPrecompose s u x) =
      originalPointQuotientPrecompose (s.map H) (H.map u)
        (originalPointQuotientCoefficientMap s H P x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientCoefficientMap_mk, originalPointQuotientPrecompose_mk,
    originalPointQuotientPrecompose_mk, originalPointQuotientCoefficientMap_mk]
  rw [H.map_comp]

/-- Coefficient point-quotient maps retain the row-map rectangle.

\(\overline H_{t,P}(R_\phi(\xi))=R_{H(\phi)}(\overline H_{s,P}(\xi))\).

Source: derived here. -/
theorem originalPointQuotientCoefficientMap_row
    (f : S ⟶ T) (x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) :
    originalPointQuotientCoefficientMap t H P (originalPointQuotientRowMap s t f x) =
      originalPointQuotientRowMap (s.map H) (t.map H) (H.mapShortComplex.map f)
        (originalPointQuotientCoefficientMap s H P x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientCoefficientMap_mk, originalPointQuotientRowMap_mk,
    originalPointQuotientRowMap_mk, originalPointQuotientCoefficientMap_mk]
  change QuotientAddGroup.mk (H.map (x ≫ f.τ₂)) =
    QuotientAddGroup.mk (H.map x ≫ H.map f.τ₂)
  rw [H.map_comp]

/-- Two-stage additive coefficients retain point-quotient mapping order.

\(\overline K_{s_H,H(P)}(\overline H_{s,P}(\xi))=\overline{H\star K}_{s,P}(\xi)\).

Source: derived here. -/
theorem originalPointQuotientCoefficientMap_comp
    {E : Type*} [Category* E] [Preadditive E] [HasZeroObject E]
    (K : D ⥤ E) [K.Additive]
    (x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) :
    originalPointQuotientCoefficientMap (s.map H) K (H.obj P)
        (originalPointQuotientCoefficientMap s H P x) =
      originalPointQuotientCoefficientMap s (H ⋙ K) P x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientCoefficientMap_mk, originalPointQuotientCoefficientMap_mk,
    originalPointQuotientCoefficientMap_mk]
  rfl

end CategoryTheory.ShortComplex.Splitting
