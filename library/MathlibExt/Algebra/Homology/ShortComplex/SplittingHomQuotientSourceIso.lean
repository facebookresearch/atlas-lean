/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientComposition

/-!
# Source isomorphisms and endHom quotients

An isomorphism e : P ≅ Q gives inverse precomposition maps on the endHom quotients. The
Hom quotient reader records precomposition by its hom map.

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
  {S : ShortComplex C} (s : S.Splitting) {P Q : C}

/-- Source isomorphisms give inverse Hom quotient precomposition maps.

\(U_{e^{-1}}(U_e(\xi))=\xi\quad(\xi\in Q_S(Q),\ e:P\cong Q)\).

Source: derived here. -/
theorem homQuotientPrecomp_hom_inv
    (e : P ≅ Q) (x : (Q ⟶ S.X₂) ⧸ ((Preadditive.rightComp Q S.g)).ker) :
    homQuotientPrecomp (S := S) e.inv (homQuotientPrecomp (S := S) e.hom x) = x := by
  rw [homQuotientPrecomp_comp, e.inv_hom_id, homQuotientPrecomp_id]

/-- The reverse source isomorphism law retains every Hom quotient class.

\(U_e(U_{e^{-1}}(\xi))=\xi\quad(\xi\in Q_S(P),\ e:P\cong Q)\).

Source: derived here. -/
theorem homQuotientPrecomp_inv_hom
    (e : P ≅ Q) (x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) :
    homQuotientPrecomp (S := S) e.hom (homQuotientPrecomp (S := S) e.inv x) = x := by
  rw [homQuotientPrecomp_comp, e.hom_inv_id, homQuotientPrecomp_id]

/-- Source isomorphisms make their Hom quotient precomposition map injective.

\(e:P\cong Q\Longrightarrow U_e\text{ is injective}\).

Source: derived here. -/
theorem homQuotientPrecomp_injective_of_isIso
    (e : P ≅ Q) : Function.Injective (homQuotientPrecomp (S := S) e.hom) := by
  intro x y h
  have hw := congrArg (homQuotientPrecomp (S := S) e.inv) h
  simpa only [homQuotientPrecomp_hom_inv] using hw

/-- Source isomorphisms make their Hom quotient precomposition map surjective.

\(e:P\cong Q\Longrightarrow U_e\text{ is surjective}\).

Source: derived here. -/
theorem homQuotientPrecomp_surjective_of_isIso
    (e : P ≅ Q) : Function.Surjective (homQuotientPrecomp (S := S) e.hom) := by
  intro x
  exact ⟨homQuotientPrecomp (S := S) e.inv x,
    homQuotientPrecomp_inv_hom e x⟩

/-- Endpoint readers retain the source-isomorphism precomposition formula.

\(\epsilon_{s,P}(U_e(\xi))=e\star\epsilon_{s,Q}(\xi)\).

Source: derived here. -/
theorem homQuotientPrecomp_reader
    (e : P ≅ Q) (x : (Q ⟶ S.X₂) ⧸ ((Preadditive.rightComp Q S.g)).ker) :
    homQuotientEquiv s P (homQuotientPrecomp (S := S) e.hom x) =
      e.hom ≫ homQuotientEquiv s Q x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientPrecomp_mk, homQuotientEquiv_mk,
    homQuotientEquiv_mk, Category.assoc]

end CategoryTheory.ShortComplex.Splitting
