/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientFunctor
public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientComposition

/-!
# Coefficient maps on endpoint Hom quotients

The Hom action of an additive functor sends the last-map kernel into the mapped last-map
kernel. Quotient descent defines the functor map; faithfulness gives its injectivity, with
no splitting needed.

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
  {S : ShortComplex C} (s : S.Splitting) (H : C ⥤ D) [H.Additive] (P : C)

/-- Coefficient Hom maps retain the last-map morphism kernel.

\(\ker G_{S,P}\subseteq H_P^{-1}(\ker G_{s_H,H(P)})\).

Source: derived here. -/
theorem homQuotientFunctor_ker_le :
    ((Preadditive.rightComp P S.g)).ker ≤
      ((Preadditive.rightComp (H.obj P) (H.map S.g))).ker.comap
        ((H.mapAddHom (X := P) (Y := S.X₂))) := by
  intro x hx
  change H.map x ≫ H.map S.g = 0
  change x ≫ S.g = 0 at hx
  rw [← H.map_comp, hx, H.map_zero]

/-- Quotient descent gives the additive coefficient morphism map.

\(\overline H_{S,P}:Q_S(P)\longrightarrow Q_{H(S)}(H(P)),\quad[x]\longmapsto[H(x)]\).

Source: derived here. -/
abbrev homQuotientFunctorMap :
    (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker →+
      (H.obj P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp (H.obj P) (H.map S.g))).ker :=
  QuotientAddGroup.map _ _ ((H.mapAddHom (X := P) (Y := S.X₂)))
    (homQuotientFunctor_ker_le H P)

/-- The coefficient quotient map retains its morphism representative.

\(\overline H_{S,P}([x])=[H(x)]\).

Source: derived here. -/
theorem homQuotientFunctorMap_mk (x : P ⟶ S.X₂) :
    homQuotientFunctorMap H P (QuotientAddGroup.mk x) =
      (QuotientAddGroup.mk (H.map x) :
        (H.obj P ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp (H.obj P) (H.map S.g))).ker) := rfl

/-- The coefficient quotient map retains the Hom quotient reader.

\(\epsilon_{s_H,H(P)}(\overline H_{S,P}(\xi))=H(\epsilon_{s,P}(\xi))\).

Source: derived here. -/
theorem homQuotientFunctorMap_reader
    (x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) :
    homQuotientEquiv (s.map H) (H.obj P)
        (homQuotientFunctorMap H P x) =
      H.map (homQuotientEquiv s P x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro x
  rw [homQuotientFunctorMap_mk]
  exact homQuotient_map_reader s H P x

/-- Faithful functors make the Hom quotient functor map injective.

\(H\text{ faithful}\Longrightarrow\overline H_{S,P}\text{ injective}\).

This holds for every short complex S: no splitting is needed. The split setting of this file is
the special case.

Source: derived here. -/
theorem homQuotientFunctorMap_injective [H.Faithful] :
    Function.Injective (homQuotientFunctorMap (S := S) H P) := by
  intro x y
  refine QuotientAddGroup.induction_on x (fun x => ?_)
  refine QuotientAddGroup.induction_on y (fun y => ?_)
  intro h
  rw [homQuotientFunctorMap_mk, homQuotientFunctorMap_mk] at h
  exact (homQuotient_map_eq_iff H P x y).mp h

end CategoryTheory.ShortComplex.Splitting
