/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientRelations

/-!
# Source and row maps on endHom quotients

Precomposition by u : Q → P and postcomposition by the middle component of a row morphism are
additive. Their kernel containments define quotient maps, with the stated representative
formulas.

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
  {S T : ShortComplex C} (s : S.Splitting) (t : T.Splitting) {P Q : C}

/-- Source precomposition retains the last-map morphism kernel.

\(\ker G_{S,P}\subseteq(u^*)^{-1}(\ker G_{s,Q})\).

Source: derived here. -/
theorem homQuotientPrecomp_ker_le (u : Q ⟶ P) :
    ((Preadditive.rightComp P S.g)).ker ≤
      ((Preadditive.rightComp Q S.g)).ker.comap ((Preadditive.leftComp S.X₂ u)) := by
  intro x hx
  change (u ≫ x) ≫ S.g = 0
  change x ≫ S.g = 0 at hx
  rw [Category.assoc, hx, Limits.comp_zero]

/-- Row maps retain the last-map morphism kernel.

\(\ker G_{S,P}\subseteq(\phi_*)^{-1}(\ker G_{t,P})\).

Source: derived here. -/
theorem homQuotientPostcomp_ker_le (f : S ⟶ T) :
    ((Preadditive.rightComp P S.g)).ker ≤
      ((Preadditive.rightComp P T.g)).ker.comap ((Preadditive.rightComp P (f).τ₂)) := by
  intro x hx
  change (x ≫ f.τ₂) ≫ T.g = 0
  change x ≫ S.g = 0 at hx
  rw [Category.assoc, f.comm₂₃, ← Category.assoc, hx, Limits.zero_comp]

/-- Quotient descent gives the source precomposition map.

\(U_u:Q_S(P)\longrightarrow Q_S(Q),\quad[x]\longmapsto[u\star x]\).

Source: derived here. -/
abbrev homQuotientPrecomp (u : Q ⟶ P) :
    (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker →+
      (Q ⟶ S.X₂) ⧸ ((Preadditive.rightComp Q S.g)).ker :=
  QuotientAddGroup.map _ _ ((Preadditive.leftComp S.X₂ u)) (homQuotientPrecomp_ker_le u)

/-- Quotient descent gives the row postcomposition map.

\(R_\phi:Q_S(P)\longrightarrow Q_T(P),\quad[x]\longmapsto[x\star\phi_2]\).

Source: derived here. -/
abbrev homQuotientPostcomp (f : S ⟶ T) :
    (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker →+
      (P ⟶ T.X₂) ⧸ ((Preadditive.rightComp P T.g)).ker :=
  QuotientAddGroup.map _ _ ((Preadditive.rightComp P (f).τ₂)) (homQuotientPostcomp_ker_le f)

/-- The source quotient map retains its representative.

\(U_u([x])=[u\star x]\).

Source: derived here. -/
theorem homQuotientPrecomp_mk (u : Q ⟶ P) (x : P ⟶ S.X₂) :
    homQuotientPrecomp u (QuotientAddGroup.mk x) =
      (QuotientAddGroup.mk (u ≫ x) :
        (Q ⟶ S.X₂) ⧸ ((Preadditive.rightComp Q S.g)).ker) := rfl

/-- The row quotient map retains its representative.

\(R_\phi([x])=[x\star\phi_2]\).

Source: derived here. -/
theorem homQuotientPostcomp_mk (f : S ⟶ T) (x : P ⟶ S.X₂) :
    homQuotientPostcomp f (QuotientAddGroup.mk x) =
      (QuotientAddGroup.mk (x ≫ f.τ₂) :
        (P ⟶ T.X₂) ⧸ ((Preadditive.rightComp P T.g)).ker) := rfl

end CategoryTheory.ShortComplex.Splitting
