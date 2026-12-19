/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointQuotientNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointCoefficientNaturality

/-!
# Additive coefficients and endpoint Hom quotients

The mapped endpoint reader sends a coefficient image of a class to the coefficient image of
its endpoint. Faithfulness reflects representative equality because it reflects equality of
the endpoint maps.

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

/-- Additive coefficient maps retain point-quotient representative equality.

\([x]=[y]\Longrightarrow[H(x)]=[H(y)]\).

Source: derived here. -/
theorem originalPointQuotient_coefficient_respects
    (x y : P ⟶ S.X₂)
    (h : (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) =
      QuotientAddGroup.mk y) :
    (QuotientAddGroup.mk (H.map x) :
      (H.obj P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) (H.obj P)).ker) =
      QuotientAddGroup.mk (H.map y) := by
  apply (originalPointQuotient_mk_eq_iff (s.map H) _ _).mpr
  have he := (originalPointQuotient_mk_eq_iff s x y).mp h
  change H.map x ≫ H.map S.g = H.map y ≫ H.map S.g
  simpa only [H.map_comp] using congrArg H.map he

/-- The coefficient-mapped quotient reader retains the endpoint point.

\(\epsilon_{s_H,H(P)}([H(x)])=H(\epsilon_{s,P}([x]))\).

Source: derived here. -/
theorem originalPointQuotient_coefficient_reader (x : P ⟶ S.X₂) :
    originalPointQuotientEquiv (s.map H) (H.obj P)
        (QuotientAddGroup.mk (H.map x) :
          (H.obj P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) (H.obj P)).ker) =
      H.map (originalPointQuotientEquiv s P
        (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker)) := by
  rw [originalPointQuotientEquiv_mk, originalPointQuotientEquiv_mk]
  exact (H.map_comp _ _).symm

/-- Additive coefficient mapping retains the section representative of every endpoint.

\(\epsilon_{s_H,H(P)}^{-1}(H(x))=[H(x\star\sigma)]\).

Source: derived here. -/
theorem originalPointQuotient_coefficient_section (x : P ⟶ S.X₃) :
    (originalPointQuotientEquiv (s.map H) (H.obj P)).symm (H.map x) =
      (QuotientAddGroup.mk (H.map (x ≫ s.s)) :
        (H.obj P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) (H.obj P)).ker) := by
  rw [originalPointQuotientEquiv_symm, H.map_comp]
  rfl

/-- Faithful additive coefficients reflect point quotient representative equality.

\([H(x)]=[H(y)]\Longleftrightarrow[x]=[y]\quad\text{if }H\text{ is faithful}\).

Source: derived here. -/
theorem originalPointQuotient_coefficient_eq_iff [H.Faithful]
    (x y : P ⟶ S.X₂) :
    (QuotientAddGroup.mk (H.map x) :
      (H.obj P ⟶ H.obj S.X₂) ⧸ (originalPointLastMap (s.map H) (H.obj P)).ker) =
        QuotientAddGroup.mk (H.map y) ↔
      (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) =
        QuotientAddGroup.mk y := by
  rw [originalPointQuotient_mk_eq_iff, originalPointQuotient_mk_eq_iff]
  change H.map x ≫ H.map S.g = H.map y ≫ H.map S.g ↔ x ≫ S.g = y ≫ S.g
  rw [← H.map_comp, ← H.map_comp]
  exact ⟨H.map_injective, congrArg H.map⟩

/-- The quotient reader detects first-map image membership after a faithful coefficient.

\(H(x)\star H(g)=0\Longleftrightarrow\exists a,\ a\star f=x\quad\text{if }H\text{ is
faithful}\).

Source: derived here. -/
theorem originalPoint_first_image_coefficient_iff [H.Faithful] (x : P ⟶ S.X₂) :
    H.map x ≫ H.map S.g = 0 ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x := by
  calc
    H.map x ≫ H.map S.g = 0 ↔ x ≫ S.g = 0 := by
      rw [← H.map_comp, ← H.map_zero]
      exact ⟨H.map_injective, congrArg H.map⟩
    _ ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x := originalPoint_kernel_iff_first_lift s P x


end CategoryTheory.ShortComplex.Splitting
