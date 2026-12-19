/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointQuotientCoefficientRectangles

/-!
# Natural transformations on endpoint Hom quotients

A natural transformation between additive functors gives a morphism of the mapped rows. Its
middle component descends to the quotient and its last component describes the endpoint
action. Naturality relates mapped points from the original category.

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
  {S : ShortComplex C} (s : S.Splitting) {H K : C ⥤ D} [H.Additive] [K.Additive]
  (a : H ⟶ K) (P : D)

/-- Coefficient row naturality gives the fixed-source point quotient map.

\(\overline a_{s,P}:Q_{s_H}(P)\longrightarrow Q_{s_K}(P),\quad[x]\longmapsto[x\star
a_{S_2}]\).

Source: derived here. -/
abbrev originalPointQuotientFunctorTransformation :
    (P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) P).ker →+
      (P ⟶ K.obj S.X₂) ⧸ (originalPointLastMap (s.map K) P).ker :=
  originalPointQuotientRowMap (s.map H) (s.map K) (S.mapNatTrans a)

/-- The coefficient-functor quotient map retains its natural component.

\(\overline a_{s,P}([x])=[x\star a_{S_2}]\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_mk (x : P ⟶ H.obj S.X₂) :
    originalPointQuotientFunctorTransformation s a P (QuotientAddGroup.mk x) =
      (QuotientAddGroup.mk (x ≫ a.app S.X₂) :
        (P ⟶ K.obj S.X₂) ⧸ (originalPointLastMap (s.map K) P).ker) := rfl

/-- Quotient readers retain the last endpoint coefficient component.

\(\epsilon_{s_K,P}(\overline a_{s,P}(\xi))=\epsilon_{s_H,P}(\xi)\star a_{S_3}\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_reader
    (x : (P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) P).ker) :
    originalPointQuotientEquiv (s.map K) P
        (originalPointQuotientFunctorTransformation s a P x) =
      originalPointQuotientEquiv (s.map H) P x ≫ a.app S.X₃ := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientFunctorTransformation_mk,
    originalPointQuotientEquiv_mk, originalPointQuotientEquiv_mk]
  change (x ≫ a.app S.X₂) ≫ K.map S.g = (x ≫ H.map S.g) ≫ a.app S.X₃
  rw [Category.assoc, ← a.naturality S.g, Category.assoc]

/-- Source precomposition retains the fixed-source coefficient-functor quotient square.

\(U_u(\overline a_{s,P}(\xi))=\overline a_{s,Q}(U_u(\xi))\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_source
    {Q : D} (u : Q ⟶ P)
    (x : (P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) P).ker) :
    originalPointQuotientPrecompose (s.map K) u
        (originalPointQuotientFunctorTransformation s a P x) =
      originalPointQuotientFunctorTransformation s a Q
        (originalPointQuotientPrecompose (s.map H) u x) := by
  exact originalPointQuotient_source_row_rectangle (s.map H) (s.map K) u
    (S.mapNatTrans a) x

/-- Points retain the mixed coefficient-functor and source-component quotient square.

\(\overline a_{s,H(Q)}([H(x)])=U_{a_Q}([K(x)])\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_original_point
    (Q : C) (x : Q ⟶ S.X₂) :
    originalPointQuotientFunctorTransformation s a (H.obj Q)
        (QuotientAddGroup.mk (H.map x) :
          (H.obj Q ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) (H.obj Q)).ker) =
      originalPointQuotientPrecompose (s.map K) (a.app Q)
        (QuotientAddGroup.mk (K.map x) :
          (K.obj Q ⟶ K.obj S.X₂) ⧸ (originalPointLastMap (s.map K) (K.obj Q)).ker) := by
  rw [originalPointQuotientFunctorTransformation_mk, originalPointQuotientPrecompose_mk]
  exact congrArg QuotientAddGroup.mk (a.naturality x)

end CategoryTheory.ShortComplex.Splitting
