/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointHomCoordinates

/-!
# Source and row naturality of endpoint coordinates

Coordinate and reconstruction maps commute with source precomposition. A row morphism gives
the coordinate or reconstruction square under the displayed retraction or section
compatibility.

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

/-- Source precomposition commutes with the endpoint point-Hom coordinates.

\(c_{s,Q}(u\star x)=(u\star c_{s,P}(x)_1,u\star c_{s,P}(x)_2)\).

Source: derived here. -/
theorem originalPointCoordinates_source (u : Q ⟶ P) (x : P ⟶ S.X₂) :
    originalPointCoordinates s Q (u ≫ x) =
      (u ≫ (originalPointCoordinates s P x).1,
        u ≫ (originalPointCoordinates s P x).2) := by
  apply Prod.ext <;> exact Category.assoc _ _ _

/-- Source precomposition commutes with supplied endpoint reconstruction.

\(j_{s,Q}(u\star a,u\star b)=u\star j_{s,P}(a,b)\).

Source: derived here. -/
theorem originalPointReconstruction_source
    (u : Q ⟶ P) (x : (P ⟶ S.X₁) × (P ⟶ S.X₃)) :
    originalPointReconstruction s Q (u ≫ x.1, u ≫ x.2) =
      u ≫ originalPointReconstruction s P x := by
  change (u ≫ x.1) ≫ S.f + (u ≫ x.2) ≫ s.s =
    u ≫ (x.1 ≫ S.f + x.2 ≫ s.s)
  rw [Preadditive.comp_add, Category.assoc, Category.assoc]

/-- The inclusion point has its first coordinate and zero last coordinate.

\(c_{s,P}(x\star f)=(x,0)\).

Source: derived here. -/
theorem originalPointCoordinates_first (x : P ⟶ S.X₁) :
    originalPointCoordinates s P (x ≫ S.f) = (x, 0) := by
  apply Prod.ext
  · exact originalPoint_retraction_lift s P x
  · rw [originalPointCoordinates, Category.assoc, S.zero, Limits.comp_zero]

/-- The supplied section point has zero first coordinate and its last coordinate.

\(c_{s,P}(x\star\sigma)=(0,x)\).

Source: derived here. -/
theorem originalPointCoordinates_last (x : P ⟶ S.X₃) :
    originalPointCoordinates s P (x ≫ s.s) = (0, x) := by
  apply Prod.ext
  · rw [originalPointCoordinates, Category.assoc, s.s_r, Limits.comp_zero]
  · exact originalPoint_section_lift s P x

/-- Splitting-compatible row morphisms retain the endpoint point-Hom coordinate square.

\(c_{t,P}(x\star\phi_2)=(c_{s,P}(x)_1\star\phi_1,c_{s,P}(x)_2\star\phi_3)\quad\text{if
}\phi_2\star r_T=r\star\phi_1\).

Source: derived here. -/
theorem originalPointCoordinates_row_map
    (f : S ⟶ T) (hr : f.τ₂ ≫ t.r = s.r ≫ f.τ₁) (x : P ⟶ S.X₂) :
    originalPointCoordinates t P (x ≫ f.τ₂) =
      ((originalPointCoordinates s P x).1 ≫ f.τ₁,
        (originalPointCoordinates s P x).2 ≫ f.τ₃) := by
  apply Prod.ext
  · change (x ≫ f.τ₂) ≫ t.r = (x ≫ s.r) ≫ f.τ₁
    rw [Category.assoc, hr, Category.assoc]
  · change (x ≫ f.τ₂) ≫ T.g = (x ≫ S.g) ≫ f.τ₃
    rw [Category.assoc, f.comm₂₃, Category.assoc]

/-- Section-compatible row maps retain endpoint point-Hom reconstruction.

\(j_{s,P}(a,b)\star\phi_2=j_{t,P}(a\star\phi_1,b\star\phi_3)\quad\text{if
}\sigma\star\phi_2=\phi_3\star\sigma_T\).

Source: derived here. -/
theorem originalPointReconstruction_row_map
    (f : S ⟶ T) (hs : s.s ≫ f.τ₂ = f.τ₃ ≫ t.s)
    (x : (P ⟶ S.X₁) × (P ⟶ S.X₃)) :
    originalPointReconstruction s P x ≫ f.τ₂ =
      originalPointReconstruction t P (x.1 ≫ f.τ₁, x.2 ≫ f.τ₃) := by
  change (x.1 ≫ S.f + x.2 ≫ s.s) ≫ f.τ₂ =
    (x.1 ≫ f.τ₁) ≫ T.f + (x.2 ≫ f.τ₃) ≫ t.s
  rw [Preadditive.add_comp, Category.assoc, ← f.comm₁₂, Category.assoc,
    Category.assoc, hs, Category.assoc]

end CategoryTheory.ShortComplex.Splitting
