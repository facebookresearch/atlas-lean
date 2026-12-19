/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointQuotientNaturality

/-!
# Source and row maps on endpoint quotients

Precomposition by u : Q → P and postcomposition by the middle component of a row morphism are
additive. Their kernel containments define quotient maps, with the stated representative
formulas.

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
  {S T : ShortComplex C} (s : S.Splitting) (t : T.Splitting) {P Q : C}

include s in
/-- Source precomposition is the additive middle-point map.

\(u^*:\operatorname{Hom}(P,S_2)\longrightarrow\operatorname{Hom}(Q,S_2),\quad x\longmapsto
u\star x\).

Source: derived here. -/
def originalPointPrecompose (u : Q ⟶ P) : (P ⟶ S.X₂) →+ (Q ⟶ S.X₂) where
  toFun x := u ≫ x
  map_zero' := Limits.comp_zero _
  map_add' x y := Preadditive.comp_add _ _ _ _ _ _

include s t in
/-- Every row map gives the additive middle-point postcomposition.

\(\phi_*:\operatorname{Hom}(P,S_2)\longrightarrow\operatorname{Hom}(P,T_2),\quad x\longmapsto
x\star\phi_2\).

Source: derived here. -/
def originalPointRowMap (f : S ⟶ T) : (P ⟶ S.X₂) →+ (P ⟶ T.X₂) where
  toFun x := x ≫ f.τ₂
  map_zero' := Limits.zero_comp _
  map_add' x y := Preadditive.add_comp _ _ _ _ _ _

/-- Source precomposition retains the last-map point kernel.

\(\ker G_{s,P}\subseteq(u^*)^{-1}(\ker G_{s,Q})\).

Source: derived here. -/
theorem originalPointPrecompose_kernel (u : Q ⟶ P) :
    (originalPointLastMap s P).ker ≤
      (originalPointLastMap s Q).ker.comap (originalPointPrecompose s u) := by
  intro x hx
  change (u ≫ x) ≫ S.g = 0
  change x ≫ S.g = 0 at hx
  rw [Category.assoc, hx, Limits.comp_zero]

/-- Row maps retain the last-map point kernel.

\(\ker G_{s,P}\subseteq(\phi_*)^{-1}(\ker G_{t,P})\).

Source: derived here. -/
theorem originalPointRowMap_kernel (f : S ⟶ T) :
    (originalPointLastMap s P).ker ≤
      (originalPointLastMap t P).ker.comap (originalPointRowMap s t f) := by
  intro x hx
  change (x ≫ f.τ₂) ≫ T.g = 0
  change x ≫ S.g = 0 at hx
  rw [Category.assoc, f.comm₂₃, ← Category.assoc, hx, Limits.zero_comp]

/-- Quotient descent gives the source precomposition map.

\(U_u:Q_s(P)\longrightarrow Q_s(Q),\quad[x]\longmapsto[u\star x]\).

Source: derived here. -/
abbrev originalPointQuotientPrecompose (u : Q ⟶ P) :
    (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker →+
      (Q ⟶ S.X₂) ⧸ (originalPointLastMap s Q).ker :=
  QuotientAddGroup.map _ _ (originalPointPrecompose s u) (originalPointPrecompose_kernel s u)

/-- Quotient descent gives the row postcomposition map.

\(R_\phi:Q_s(P)\longrightarrow Q_t(P),\quad[x]\longmapsto[x\star\phi_2]\).

Source: derived here. -/
abbrev originalPointQuotientRowMap (f : S ⟶ T) :
    (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker →+
      (P ⟶ T.X₂) ⧸ (originalPointLastMap t P).ker :=
  QuotientAddGroup.map _ _ (originalPointRowMap s t f) (originalPointRowMap_kernel s t f)

/-- The source quotient map retains its preformed representative.

\(U_u([x])=[u\star x]\).

Source: derived here. -/
theorem originalPointQuotientPrecompose_mk (u : Q ⟶ P) (x : P ⟶ S.X₂) :
    originalPointQuotientPrecompose s u (QuotientAddGroup.mk x) =
      (QuotientAddGroup.mk (u ≫ x) :
        (Q ⟶ S.X₂) ⧸ (originalPointLastMap s Q).ker) := rfl

/-- The row quotient map retains its preformed representative.

\(R_\phi([x])=[x\star\phi_2]\).

Source: derived here. -/
theorem originalPointQuotientRowMap_mk (f : S ⟶ T) (x : P ⟶ S.X₂) :
    originalPointQuotientRowMap s t f (QuotientAddGroup.mk x) =
      (QuotientAddGroup.mk (x ≫ f.τ₂) :
        (P ⟶ T.X₂) ⧸ (originalPointLastMap t P).ker) := rfl

end CategoryTheory.ShortComplex.Splitting
