/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointFunctorComponentCriteria

/-!
# Composition of quotient transformations

Quotient transformations compose in the order of their natural transformations. Their
endpoint reader gives identity and inverse laws and shows that equal last components give
equal quotient actions.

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
  {S : ShortComplex C} (s : S.Splitting)
  {H K L : C ⥤ D} [H.Additive] [K.Additive] [L.Additive] (P : D)

/-- Point quotient functor coefficients compose in their natural order.

\(\overline b_{s,P}(\overline a_{s,P}(\xi))=\overline{a\star b}_{s,P}(\xi)\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_comp
    (a : H ⟶ K) (b : K ⟶ L)
    (x : (P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) P).ker) :
    originalPointQuotientFunctorTransformation s b P
        (originalPointQuotientFunctorTransformation s a P x) =
      originalPointQuotientFunctorTransformation s (a ≫ b) P x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientFunctorTransformation_mk,
    originalPointQuotientFunctorTransformation_mk,
    originalPointQuotientFunctorTransformation_mk]
  change QuotientAddGroup.mk ((x ≫ a.app S.X₂) ≫ b.app S.X₂) =
    QuotientAddGroup.mk (x ≫ (a.app S.X₂ ≫ b.app S.X₂))
  rw [Category.assoc]

/-- The identity coefficient transformation retains every point quotient class.

\(\overline{1_H}_{s,P}(\xi)=\xi\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_id
    (x : (P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) P).ker) :
    originalPointQuotientFunctorTransformation s (𝟙 H) P x = x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientFunctorTransformation_mk]
  change QuotientAddGroup.mk (x ≫ 𝟙 _) = QuotientAddGroup.mk x
  rw [Category.comp_id]

/-- Inverse coefficient transformations give inverse point quotient maps.

\(\overline{a^{-1}}_{s,P}(\overline a_{s,P}(\xi))=\xi\quad(a:H\cong K)\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_inverse
    (a : H ≅ K)
    (x : (P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) P).ker) :
    originalPointQuotientFunctorTransformation s a.inv P
        (originalPointQuotientFunctorTransformation s a.hom P x) = x := by
  rw [originalPointQuotientFunctorTransformation_comp, a.hom_inv_id,
    originalPointQuotientFunctorTransformation_id]

/-- The point quotient reader detects equality of fixed-source coefficient maps.

\(a_{S_3}=b_{S_3}\Longrightarrow\overline a_{s,P}(\xi)=\overline b_{s,P}(\xi)\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_eq_of_last_component
    (a b : H ⟶ K) (hab : a.app S.X₃ = b.app S.X₃)
    (x : (P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) P).ker) :
    originalPointQuotientFunctorTransformation s a P x =
      originalPointQuotientFunctorTransformation s b P x := by
  apply (originalPointQuotientEquiv (s.map K) P).injective
  rw [originalPointQuotientFunctorTransformation_reader,
    originalPointQuotientFunctorTransformation_reader, hab]

end CategoryTheory.ShortComplex.Splitting
