/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientMaps

/-!
# Source and row composition on endHom quotients

The representative formulas prove ordered row composition, contravariant source composition,
the mixed rectangle and identity laws.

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

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T U : ShortComplex C} (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
  {P Q R : C}

/-- Row quotient maps retain ordered source-row composition.

\(R_\psi(R_\phi(\xi))=R_{\phi\star\psi}(\xi)\).

Source: derived here. -/
theorem homQuotientPostcomp_comp
    (f : S ⟶ T) (g : T ⟶ U)
    (x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) :
    homQuotientPostcomp g (homQuotientPostcomp f x) =
      homQuotientPostcomp (f ≫ g) x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientPostcomp_mk, homQuotientPostcomp_mk,
    homQuotientPostcomp_mk]
  change QuotientAddGroup.mk ((x ≫ f.τ₂) ≫ g.τ₂) =
    QuotientAddGroup.mk (x ≫ (f.τ₂ ≫ g.τ₂))
  rw [Category.assoc]

/-- Source precomposition retains the ordered source composite on Hom quotients.

\(U_b(U_a(\xi))=U_{b\star a}(\xi)\).

Source: derived here. -/
theorem homQuotientPrecomp_comp
    (a : Q ⟶ P) (b : R ⟶ Q)
    (x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) :
    homQuotientPrecomp b (homQuotientPrecomp a x) =
      homQuotientPrecomp (b ≫ a) x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientPrecomp_mk, homQuotientPrecomp_mk,
    homQuotientPrecomp_mk]
  change QuotientAddGroup.mk (b ≫ (a ≫ x)) = QuotientAddGroup.mk ((b ≫ a) ≫ x)
  rw [Category.assoc]

/-- Row maps and source precomposition retain their mixed Hom-quotient rectangle.

\(U_a(R_\phi(\xi))=R_\phi(U_a(\xi))\).

Source: derived here. -/
theorem homQuotient_precomp_postcomp_rectangle
    (a : Q ⟶ P) (f : S ⟶ T)
    (x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) :
    homQuotientPrecomp a (homQuotientPostcomp f x) =
      homQuotientPostcomp f (homQuotientPrecomp a x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientPrecomp_mk, homQuotientPostcomp_mk,
    homQuotientPostcomp_mk, homQuotientPrecomp_mk]
  change QuotientAddGroup.mk (a ≫ (x ≫ f.τ₂)) = QuotientAddGroup.mk ((a ≫ x) ≫ f.τ₂)
  rw [Category.assoc]

/-- The identity source map retains every Hom quotient class.

\(U_{1_P}(\xi)=\xi\).

Source: derived here. -/
theorem homQuotientPrecomp_id
    (x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) :
    homQuotientPrecomp (𝟙 P) x = x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientPrecomp_mk, Category.id_comp]

/-- The identity row map retains every Hom quotient class.

\(R_{1_S}(\xi)=\xi\).

Source: derived here. -/
theorem homQuotientPostcomp_id
    (x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) :
    homQuotientPostcomp (𝟙 S) x = x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientPostcomp_mk, ShortComplex.id_τ₂, Category.comp_id]

end CategoryTheory.ShortComplex.Splitting
