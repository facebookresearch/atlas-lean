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

Quotient transformations compose in the order of their natural transformations, satisfy
identity and inverse laws, and equal last components give equal quotient actions.

Let C have zero morphisms, let D be preadditive and let S₁ → S₂ → S₃ be a short complex in C,
with maps f : S₁ → S₂ and g : S₂ → S₃. Composition x⋆y means y∘x. The functors H, K, L : C → D
need only preserve zero morphisms. For a source P in D, set
Q_{H(S)}(P)=Hom(P,H(S₂))/ker(x↦x⋆H(g)). No statement here needs a splitting of S or
additive functors: the case of a preadditive C, additive functors and a split S is a special case.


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

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C}
  {H K L : C ⥤ D} [H.PreservesZeroMorphisms] [K.PreservesZeroMorphisms]
  [L.PreservesZeroMorphisms] (P : D)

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

/-- Equal last components give equal fixed-source quotient maps; no splitting of S is needed.

\(a_{S_3}=b_{S_3}\Longrightarrow\overline a_{S,P}(\xi)=\overline b_{S,P}(\xi)\).

Source: derived here. The split case, previously proved through the Hom quotient reader, is a
special case. -/
theorem homQuotientNatTrans_eq_of_last_component
    (a b : H ⟶ K) (hab : a.app S.X₃ = b.app S.X₃)
    (x : (P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp P (H.map S.g))).ker) :
    homQuotientNatTrans a P x =
      homQuotientNatTrans b P x := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  change (QuotientAddGroup.mk (x ≫ a.app S.X₂) :
      (P ⟶ K.obj S.X₂) ⧸ ((Preadditive.rightComp P (K.map S.g))).ker) =
    QuotientAddGroup.mk (x ≫ b.app S.X₂)
  rw [QuotientAddGroup.eq]
  change (-(x ≫ a.app S.X₂) + x ≫ b.app S.X₂) ≫ K.map S.g = 0
  rw [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, Category.assoc,
    ← a.naturality S.g, ← b.naturality S.g, hab]
  simp only [neg_add_cancel]

end CategoryTheory.ShortComplex.Splitting
