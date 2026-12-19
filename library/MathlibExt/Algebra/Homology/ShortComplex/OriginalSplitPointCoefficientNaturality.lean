/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointFunctorExactness

/-!
# Source and coefficient naturality of split-row lifts

Precomposition carries section and kernel lifts to the corresponding lifts for the new
source. An additive functor carries the section and retraction identities to the mapped row.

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
  {S : ShortComplex C} (s : S.Splitting) {P Q : C}

/-- Source precomposition retains the first-map lifting condition.

\(((u\star x)\star r)\star f=u\star x\quad\text{if }x\star g=0\).

Source: derived here. -/
theorem originalPoint_kernel_lift_source
    (u : Q ⟶ P) (x : P ⟶ S.X₂) (hx : x ≫ S.g = 0) :
    ((u ≫ x) ≫ s.r) ≫ S.f = u ≫ x := by
  simpa only [Category.assoc] using
    congrArg (fun z => u ≫ z) (originalPoint_kernel_lift s P x hx)

/-- Source precomposition retains the last-map section lift condition.

\(((u\star x)\star\sigma)\star g=u\star x\).

Source: derived here. -/
theorem originalPoint_section_lift_source
    (u : Q ⟶ P) (x : P ⟶ S.X₃) :
    ((u ≫ x) ≫ s.s) ≫ S.g = u ≫ x := by
  simpa only [Category.assoc] using
    congrArg (fun z => u ≫ z) (originalPoint_section_lift s P x)

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (H : C ⥤ D) [H.Additive]

/-- Additive coefficients retain the point-map section lift.

\(H(x\star\sigma)=H(x)\star H(\sigma)\).

Source: derived here. -/
theorem originalPoint_section_coefficient (x : P ⟶ S.X₃) :
    H.map (x ≫ s.s) = H.map x ≫ (s.map H).s := H.map_comp _ _

/-- Additive coefficients retain the point-map retraction lift.

\(H(x\star r)=H(x)\star H(r)\).

Source: derived here. -/
theorem originalPoint_retraction_coefficient (x : P ⟶ S.X₂) :
    H.map (x ≫ s.r) = H.map x ≫ (s.map H).r := H.map_comp _ _

/-- Additive coefficients retain the point-kernel lift identity.

\((H(x)\star H(r))\star H(f)=H(x)\quad\text{if }x\star g=0\).

Source: derived here. -/
theorem originalPoint_kernel_lift_coefficient
    (x : P ⟶ S.X₂) (hx : x ≫ S.g = 0) :
    (H.map x ≫ (s.map H).r) ≫ H.map S.f = H.map x := by
  rw [← H.map_comp, ← H.map_comp, originalPoint_kernel_lift s P x hx]

/-- Additive coefficients retain the point-section lift identity.

\((H(x)\star H(\sigma))\star H(g)=H(x)\).

Source: derived here. -/
theorem originalPoint_section_lift_coefficient (x : P ⟶ S.X₃) :
    (H.map x ≫ (s.map H).s) ≫ H.map S.g = H.map x := by
  rw [← H.map_comp, ← H.map_comp, originalPoint_section_lift s P x]

end CategoryTheory.ShortComplex.Splitting
