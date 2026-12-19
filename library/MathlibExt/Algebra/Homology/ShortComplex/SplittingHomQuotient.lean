/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomKernel
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The quotient of middle Hom maps by the first-map image

The last-map homomorphism has kernel equal to the first-map image and is surjective through
the section. QuotientAddGroup.quotientKerEquivOfRightInverse identifies its quotient with the
endpoint Hom
group.

Let C be preadditive and let S₁ → S₂ → S₃ be a short complex with splitting s.
Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. Composition x⋆y means y∘x.
For a source P, set Q_S(P)=Hom(P,S₂)/ker(x↦x⋆g). The splitting identifies
this group with Hom(P,S₃) by ε_{s,P}([x])=x⋆g.

-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S : ShortComplex C} (s : S.Splitting) (P : C)

include s in
/-- The kernel of the last morphism map is the image of the first morphism map.

\(\ker G_{S,P}=\operatorname{im}F_{S,P}\).

Source: derived here. -/
theorem rightComp_g_ker_eq_range_f :
    ((Preadditive.rightComp P S.g)).ker = ((Preadditive.rightComp P S.f)).range := by
  ext x
  change x ≫ S.g = 0 ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x
  exact comp_g_eq_zero_iff_exists_comp_f s P x

include s in
/-- The last morphism map is surjective through the section.

\(G_{S,P}\text{ is surjective}\).

Source: derived here. -/
theorem rightComp_g_surjective : Function.Surjective ((Preadditive.rightComp P S.g)) :=
  comp_g_surjective s P

/-- The first isomorphism map reads the endpoint Hom quotient.

\(\epsilon_{s,P}:Q_S(P)\xrightarrow{\ \sim\ }\operatorname{Hom}(P,S_3),\quad[x]\longmapsto
x\star g\).

Source: derived here. -/
abbrev homQuotientEquiv :
    (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker ≃+ (P ⟶ S.X₃) :=
  QuotientAddGroup.quotientKerEquivOfRightInverse ((Preadditive.rightComp P S.g))
    (fun x => x ≫ s.s) (comp_section_comp_g s P)

/-- The quotient equivalence sends an morphism to the middle object class to its last endpoint.

\(\epsilon_{s,P}([x])=x\star g\).

Source: derived here. -/
theorem homQuotientEquiv_mk (x : P ⟶ S.X₂) :
    homQuotientEquiv s P
      (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) = x ≫ S.g := rfl

/-- The section represents every Hom-quotient inverse class.

\(\epsilon_{s,P}^{-1}(x)=[x\star\sigma]\).

Source: derived here. -/
theorem homQuotientEquiv_symm (x : P ⟶ S.X₃) :
    (homQuotientEquiv s P).symm x =
      (QuotientAddGroup.mk (x ≫ s.s) : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) := rfl

end CategoryTheory.ShortComplex.Splitting
