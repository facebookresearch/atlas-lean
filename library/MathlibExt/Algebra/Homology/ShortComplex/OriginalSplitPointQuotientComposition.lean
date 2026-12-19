/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointQuotientMaps

/-!
# Source and row composition on endpoint quotients

The representative formulas prove ordered row composition, contravariant source composition,
the mixed rectangle and identity laws.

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

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S T U : ShortComplex C} (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
  {P Q R : C}

/-- Row quotient maps retain ordered source-row composition.

\(R_\psi(R_\phi(\xi))=R_{\phi\star\psi}(\xi)\).

Source: derived here. -/
theorem originalPointQuotientRowMap_comp
    (f : S ⟶ T) (g : T ⟶ U)
    (x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) :
    originalPointQuotientRowMap t u g (originalPointQuotientRowMap s t f x) =
      originalPointQuotientRowMap s u (f ≫ g) x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientRowMap_mk, originalPointQuotientRowMap_mk,
    originalPointQuotientRowMap_mk]
  change QuotientAddGroup.mk ((x ≫ f.τ₂) ≫ g.τ₂) =
    QuotientAddGroup.mk (x ≫ (f.τ₂ ≫ g.τ₂))
  rw [Category.assoc]

/-- Source precomposition retains the ordered source composite on point quotients.

\(U_b(U_a(\xi))=U_{b\star a}(\xi)\).

Source: derived here. -/
theorem originalPointQuotientPrecompose_comp
    (a : Q ⟶ P) (b : R ⟶ Q)
    (x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) :
    originalPointQuotientPrecompose s b (originalPointQuotientPrecompose s a x) =
      originalPointQuotientPrecompose s (b ≫ a) x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientPrecompose_mk, originalPointQuotientPrecompose_mk,
    originalPointQuotientPrecompose_mk]
  change QuotientAddGroup.mk (b ≫ (a ≫ x)) = QuotientAddGroup.mk ((b ≫ a) ≫ x)
  rw [Category.assoc]

/-- Row maps and source precomposition retain their mixed point-quotient rectangle.

\(U_a(R_\phi(\xi))=R_\phi(U_a(\xi))\).

Source: derived here. -/
theorem originalPointQuotient_source_row_rectangle
    (a : Q ⟶ P) (f : S ⟶ T)
    (x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) :
    originalPointQuotientPrecompose t a (originalPointQuotientRowMap s t f x) =
      originalPointQuotientRowMap s t f (originalPointQuotientPrecompose s a x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientPrecompose_mk, originalPointQuotientRowMap_mk,
    originalPointQuotientRowMap_mk, originalPointQuotientPrecompose_mk]
  change QuotientAddGroup.mk (a ≫ (x ≫ f.τ₂)) = QuotientAddGroup.mk ((a ≫ x) ≫ f.τ₂)
  rw [Category.assoc]

/-- The identity source map retains every point quotient class.

\(U_{1_P}(\xi)=\xi\).

Source: derived here. -/
theorem originalPointQuotientPrecompose_id
    (x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) :
    originalPointQuotientPrecompose s (𝟙 P) x = x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientPrecompose_mk, Category.id_comp]

/-- The identity row map retains every point quotient class.

\(R_{1_S}(\xi)=\xi\).

Source: derived here. -/
theorem originalPointQuotientRowMap_id
    (x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) :
    originalPointQuotientRowMap s s (𝟙 S) x = x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientRowMap_mk, ShortComplex.id_τ₂, Category.comp_id]

end CategoryTheory.ShortComplex.Splitting
