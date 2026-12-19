/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointQuotientComposition

/-!
# Source isomorphisms and endpoint quotients

An isomorphism e : P ≅ Q gives inverse precomposition maps on the endpoint quotients. The
endpoint reader records precomposition by its hom map.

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
  {S : ShortComplex C} (s : S.Splitting) {P Q : C}

/-- Source isomorphisms give inverse point quotient precomposition maps.

\(U_{e^{-1}}(U_e(\xi))=\xi\quad(\xi\in Q_s(Q),\ e:P\cong Q)\).

Source: derived here. -/
theorem originalPointQuotientPrecompose_hom_inv
    (e : P ≅ Q) (x : (Q ⟶ S.X₂) ⧸ (originalPointLastMap s Q).ker) :
    originalPointQuotientPrecompose s e.inv (originalPointQuotientPrecompose s e.hom x) = x := by
  rw [originalPointQuotientPrecompose_comp, e.inv_hom_id, originalPointQuotientPrecompose_id]

/-- The reverse source isomorphism law retains every point quotient class.

\(U_e(U_{e^{-1}}(\xi))=\xi\quad(\xi\in Q_s(P),\ e:P\cong Q)\).

Source: derived here. -/
theorem originalPointQuotientPrecompose_inv_hom
    (e : P ≅ Q) (x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) :
    originalPointQuotientPrecompose s e.hom (originalPointQuotientPrecompose s e.inv x) = x := by
  rw [originalPointQuotientPrecompose_comp, e.hom_inv_id, originalPointQuotientPrecompose_id]

/-- Source isomorphisms make their point quotient precomposition map injective.

\(e:P\cong Q\Longrightarrow U_e\text{ is injective}\).

Source: derived here. -/
theorem originalPointQuotientPrecompose_injective_of_isIso
    (e : P ≅ Q) : Function.Injective (originalPointQuotientPrecompose s e.hom) := by
  intro x y h
  have hw := congrArg (originalPointQuotientPrecompose s e.inv) h
  simpa only [originalPointQuotientPrecompose_hom_inv] using hw

/-- Source isomorphisms make their point quotient precomposition map surjective.

\(e:P\cong Q\Longrightarrow U_e\text{ is surjective}\).

Source: derived here. -/
theorem originalPointQuotientPrecompose_surjective_of_isIso
    (e : P ≅ Q) : Function.Surjective (originalPointQuotientPrecompose s e.hom) := by
  intro x
  exact ⟨originalPointQuotientPrecompose s e.inv x,
    originalPointQuotientPrecompose_inv_hom s e x⟩

/-- Endpoint readers retain the source-isomorphism precomposition formula.

\(\epsilon_{s,P}(U_e(\xi))=e\star\epsilon_{s,Q}(\xi)\).

Source: derived here. -/
theorem originalPointQuotientPrecompose_reader
    (e : P ≅ Q) (x : (Q ⟶ S.X₂) ⧸ (originalPointLastMap s Q).ker) :
    originalPointQuotientEquiv s P (originalPointQuotientPrecompose s e.hom x) =
      e.hom ≫ originalPointQuotientEquiv s Q x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientPrecompose_mk, originalPointQuotientEquiv_mk,
    originalPointQuotientEquiv_mk, Category.assoc]

end CategoryTheory.ShortComplex.Splitting
