/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientComponentCriteria

/-!
# Composition of quotient transformations

Quotient transformations compose in the order of their natural transformations. Their
Hom quotient reader gives identity and inverse laws and shows that equal last components give
equal quotient actions.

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
  {S : ShortComplex C} (s : S.Splitting)
  {H K L : C ⥤ D} [H.Additive] [K.Additive] [L.Additive] (P : D)

/-- Point quotient functor coefficients compose in their natural order.

\(\overline b_{s,P}(\overline a_{S,P}(\xi))=\overline{a\star b}_{s,P}(\xi)\).

Source: derived here. -/
theorem homQuotientNatTrans_comp
    (a : H ⟶ K) (b : K ⟶ L)
    (x : (P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp P (H.map S.g))).ker) :
    homQuotientNatTrans b P
        (homQuotientNatTrans a P x) =
      homQuotientNatTrans (a ≫ b) P x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientNatTrans_mk,
    homQuotientNatTrans_mk,
    homQuotientNatTrans_mk]
  change QuotientAddGroup.mk ((x ≫ a.app S.X₂) ≫ b.app S.X₂) =
    QuotientAddGroup.mk (x ≫ (a.app S.X₂ ≫ b.app S.X₂))
  rw [Category.assoc]

/-- The identity natural transformation retains every Hom quotient class.

\(\overline{1_H}_{s,P}(\xi)=\xi\).

Source: derived here. -/
theorem homQuotientNatTrans_id
    (x : (P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp P (H.map S.g))).ker) :
    homQuotientNatTrans (𝟙 H) P x = x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientNatTrans_mk]
  change QuotientAddGroup.mk (x ≫ 𝟙 _) = QuotientAddGroup.mk x
  rw [Category.comp_id]

/-- Inverse natural transformations give inverse Hom quotient maps.

\(\overline{a^{-1}}_{s,P}(\overline a_{S,P}(\xi))=\xi\quad(a:H\cong K)\).

Source: derived here. -/
theorem homQuotientNatTrans_inverse
    (a : H ≅ K)
    (x : (P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp P (H.map S.g))).ker) :
    homQuotientNatTrans a.inv P
        (homQuotientNatTrans a.hom P x) = x := by
  rw [homQuotientNatTrans_comp, a.hom_inv_id,
    homQuotientNatTrans_id]

include s in
/-- The Hom quotient reader detects equality of fixed-source functor maps.

\(a_{S_3}=b_{S_3}\Longrightarrow\overline a_{S,P}(\xi)=\overline b_{s,P}(\xi)\).

Source: derived here. -/
theorem homQuotientNatTrans_eq_of_last_component
    (a b : H ⟶ K) (hab : a.app S.X₃ = b.app S.X₃)
    (x : (P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp P (H.map S.g))).ker) :
    homQuotientNatTrans a P x =
      homQuotientNatTrans b P x := by
  apply (homQuotientEquiv (s.map K) P).injective
  rw [homQuotientNatTrans_reader,
    homQuotientNatTrans_reader, hab]

end CategoryTheory.ShortComplex.Splitting
