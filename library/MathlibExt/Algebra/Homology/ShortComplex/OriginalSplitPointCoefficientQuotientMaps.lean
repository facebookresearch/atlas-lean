/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointCoefficientQuotient
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointQuotientComposition

/-!
# Coefficient maps on endpoint Hom quotients

The Hom action of an additive functor sends the last-map kernel into the mapped last-map
kernel. Quotient descent defines the coefficient map; its reader formula gives injectivity
under faithfulness.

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
  {S : ShortComplex C} (s : S.Splitting) (H : C ⥤ D) [H.Additive] (P : C)

include s in
/-- The coefficient point map uses the additive functor action on Hom.

\(H_P:\operatorname{Hom}(P,S_2)\longrightarrow\operatorname{Hom}(H(P),H(S_2)),\quad
x\longmapsto H(x)\).

Source: derived here. -/
def originalPointCoefficientMap : (P ⟶ S.X₂) →+ (H.obj P ⟶ H.obj S.X₂) where
  toFun x := H.map x
  map_zero' := H.map_zero _ _
  map_add' x y := H.map_add x y

/-- Coefficient Hom maps retain the last-map point kernel.

\(\ker G_{s,P}\subseteq H_P^{-1}(\ker G_{s_H,H(P)})\).

Source: derived here. -/
theorem originalPointCoefficientMap_kernel :
    (originalPointLastMap s P).ker ≤
      (originalPointLastMap (s.map H) (H.obj P)).ker.comap
        (originalPointCoefficientMap s H P) := by
  intro x hx
  change H.map x ≫ H.map S.g = 0
  change x ≫ S.g = 0 at hx
  rw [← H.map_comp, hx, H.map_zero]

/-- Quotient descent gives the additive coefficient point map.

\(\overline H_{s,P}:Q_s(P)\longrightarrow Q_{s_H}(H(P)),\quad[x]\longmapsto[H(x)]\).

Source: derived here. -/
abbrev originalPointQuotientCoefficientMap :
    (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker →+
      (H.obj P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) (H.obj P)).ker :=
  QuotientAddGroup.map _ _ (originalPointCoefficientMap s H P)
    (originalPointCoefficientMap_kernel s H P)

/-- The coefficient quotient map retains its preformed point representative.

\(\overline H_{s,P}([x])=[H(x)]\).

Source: derived here. -/
theorem originalPointQuotientCoefficientMap_mk (x : P ⟶ S.X₂) :
    originalPointQuotientCoefficientMap s H P (QuotientAddGroup.mk x) =
      (QuotientAddGroup.mk (H.map x) :
        (H.obj P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) (H.obj P)).ker) := rfl

/-- The coefficient quotient map retains the endpoint reader.

\(\epsilon_{s_H,H(P)}(\overline H_{s,P}(\xi))=H(\epsilon_{s,P}(\xi))\).

Source: derived here. -/
theorem originalPointQuotientCoefficientMap_reader
    (x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) :
    originalPointQuotientEquiv (s.map H) (H.obj P)
        (originalPointQuotientCoefficientMap s H P x) =
      H.map (originalPointQuotientEquiv s P x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [originalPointQuotientCoefficientMap_mk]
  exact originalPointQuotient_coefficient_reader s H P x

/-- Faithful coefficients make the point quotient coefficient map injective.

\(H\text{ faithful}\Longrightarrow\overline H_{s,P}\text{ injective}\).

Source: derived here. -/
theorem originalPointQuotientCoefficientMap_injective [H.Faithful] :
    Function.Injective (originalPointQuotientCoefficientMap s H P) := by
  intro x y h
  apply (originalPointQuotientEquiv s P).injective
  have hv := congrArg (originalPointQuotientEquiv (s.map H) (H.obj P)) h
  rw [originalPointQuotientCoefficientMap_reader,
    originalPointQuotientCoefficientMap_reader] at hv
  exact H.map_injective hv

end CategoryTheory.ShortComplex.Splitting
