/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomCoordinates

/-!
# Source and row naturality of endpoint coordinates

Coordinate and reconstruction maps commute with source precomposition. A row morphism gives
the coordinate or reconstruction square under the displayed retraction or section
compatibility.

Let C be preadditive and let S₁ → S₂ → S₃ be a short complex with splitting s.
Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. Composition x⋆y means y∘x.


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

/-- Source precomposition commutes with the endpoint Hom coordinates.

\(c_{s,Q}(u\star x)=(u\star c_{s,P}(x)_1,u\star c_{s,P}(x)_2)\).

Source: derived here. -/
theorem homCoordinates_precomp (u : Q ⟶ P) (x : P ⟶ S.X₂) :
    homCoordinates s Q (u ≫ x) =
      (u ≫ (homCoordinates s P x).1,
        u ≫ (homCoordinates s P x).2) := by
  apply Prod.ext <;> exact Category.assoc _ _ _

/-- Source precomposition commutes with endpoint reconstruction.

\(j_{s,Q}(u\star a,u\star b)=u\star j_{s,P}(a,b)\).

Source: derived here. -/
theorem homReconstruction_precomp
    (u : Q ⟶ P) (x : (P ⟶ S.X₁) × (P ⟶ S.X₃)) :
    homReconstruction s Q (u ≫ x.1, u ≫ x.2) =
      u ≫ homReconstruction s P x := by
  change (u ≫ x.1) ≫ S.f + (u ≫ x.2) ≫ s.s =
    u ≫ (x.1 ≫ S.f + x.2 ≫ s.s)
  rw [Preadditive.comp_add, Category.assoc, Category.assoc]

/-- The inclusion morphism has its first coordinate and zero last coordinate.

\(c_{s,P}(x\star f)=(x,0)\).

Source: derived here. -/
theorem homCoordinates_first (x : P ⟶ S.X₁) :
    homCoordinates s P (x ≫ S.f) = (x, 0) := by
  apply Prod.ext
  · exact comp_f_comp_retraction s P x
  · change (x ≫ S.f) ≫ S.g = 0
    rw [Category.assoc, S.zero, Limits.comp_zero]

/-- The section morphism has zero first coordinate and its last coordinate.

\(c_{s,P}(x\star\sigma)=(0,x)\).

Source: derived here. -/
theorem homCoordinates_last (x : P ⟶ S.X₃) :
    homCoordinates s P (x ≫ s.s) = (0, x) := by
  apply Prod.ext
  · change (x ≫ s.s) ≫ s.r = 0
    rw [Category.assoc, s.s_r, Limits.comp_zero]
  · exact comp_section_comp_g s P x

/-- Splitting-compatible row morphisms retain the endpoint Hom coordinate square.

\(c_{t,P}(x\star\phi_2)=(c_{s,P}(x)_1\star\phi_1,c_{s,P}(x)_2\star\phi_3)\quad\text{if
}\phi_2\star r_T=r\star\phi_1\).

Source: derived here. -/
theorem homCoordinates_postcomp_map
    (f : S ⟶ T) (hr : f.τ₂ ≫ t.r = s.r ≫ f.τ₁) (x : P ⟶ S.X₂) :
    homCoordinates t P (x ≫ f.τ₂) =
      ((homCoordinates s P x).1 ≫ f.τ₁,
        (homCoordinates s P x).2 ≫ f.τ₃) := by
  apply Prod.ext
  · change (x ≫ f.τ₂) ≫ t.r = (x ≫ s.r) ≫ f.τ₁
    rw [Category.assoc, hr, Category.assoc]
  · change (x ≫ f.τ₂) ≫ T.g = (x ≫ S.g) ≫ f.τ₃
    rw [Category.assoc, f.comm₂₃, Category.assoc]

/-- Section-compatible row maps retain endpoint Hom reconstruction.

\(j_{s,P}(a,b)\star\phi_2=j_{t,P}(a\star\phi_1,b\star\phi_3)\quad\text{if
}\sigma\star\phi_2=\phi_3\star\sigma_T\).

Source: derived here. -/
theorem homReconstruction_postcomp_map
    (f : S ⟶ T) (hs : s.s ≫ f.τ₂ = f.τ₃ ≫ t.s)
    (x : (P ⟶ S.X₁) × (P ⟶ S.X₃)) :
    homReconstruction s P x ≫ f.τ₂ =
      homReconstruction t P (x.1 ≫ f.τ₁, x.2 ≫ f.τ₃) := by
  change (x.1 ≫ S.f + x.2 ≫ s.s) ≫ f.τ₂ =
    (x.1 ≫ f.τ₁) ≫ T.f + (x.2 ≫ f.τ₃) ≫ t.s
  rw [Preadditive.add_comp, Category.assoc, ← f.comm₁₂, Category.assoc,
    Category.assoc, hs, Category.assoc]

end CategoryTheory.ShortComplex.Splitting
