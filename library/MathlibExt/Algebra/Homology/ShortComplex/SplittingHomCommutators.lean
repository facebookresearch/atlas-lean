/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMorphismComposition
public meta import Mathlib.Tactic.Abel

/-!
# Commutators in split-row coordinates

Let C be preadditive, let S and T be short complexes, and let s and t be splittings.
The existing morphism homMk s t p q d has endpoint maps p and q and section defect d.
Write g and f for the last and first maps of a row; composition is diagrammatic.

For an endomorphism p of S₁ and u : S₃ → S₁, the two composites of the unit shear
(1,1,u) and the endpoint dilation (p,1,0) have the same endpoint maps. Their middle
commutator is g⋆(u⋆p-u)⋆f. No commutative square is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T : ShortComplex C}

/-- Morphisms with the same endpoints differ by the difference of their section defects.

For splittings s,t and coordinates p,q,d,e, \(m(p,q,d)-m(p,q,e)=g\star(d-e)\star f\).

Source: derived here from the existing coordinate construction. -/
theorem homMk_middle_sub_eq
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d e : S.X₃ ⟶ T.X₁) :
    (homMk s t p q d).τ₂ - (homMk s t p q e).τ₂ = S.g ≫ (d - e) ≫ T.f := by
  change
    (s.r ≫ p ≫ T.f + S.g ≫ q ≫ t.s + S.g ≫ d ≫ T.f) -
        (s.r ≫ p ≫ T.f + S.g ≫ q ≫ t.s + S.g ≫ e ≫ T.f) =
      S.g ≫ (d - e) ≫ T.f
  simp only [Preadditive.comp_sub, Preadditive.sub_comp]
  abel

/-- A unit shear and an endpoint dilation have commutator determined by u⋆p-u.

For a splitting s, \([A_u,B_p]_2=g\star(u\star p-u)\star f\), where
\(A_u=m(1,1,u)\) and \(B_p=m(p,1,0)\).

Source: derived here from homMk_comp and the defect-difference formula. -/
theorem homMk_shear_dilation_middle_sub
    (s : S.Splitting) (u : S.X₃ ⟶ S.X₁) (p : S.X₁ ⟶ S.X₁) :
    (homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u ≫ homMk s s p (𝟙 S.X₃) 0).τ₂ -
        (homMk s s p (𝟙 S.X₃) 0 ≫ homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u).τ₂ =
      S.g ≫ (u ≫ p - u) ≫ S.f := by
  rw [homMk_comp, homMk_comp]
  simp only [Category.id_comp, Category.comp_id, Limits.comp_zero,
    Limits.zero_comp, add_zero, zero_add]
  exact homMk_middle_sub_eq s s p (𝟙 S.X₃) (u ≫ p) u

/-- An integer dilation has the corresponding integer multiple of the shear commutator.

For n∈ℤ, \([A_u,B_{1+n}]_2=n\,\bigl(g\star u\star f\bigr)\).

Source: derived here using the canonical integer action on Hom groups. -/
theorem homMk_shear_integer_dilation_middle_sub
    (s : S.Splitting) (u : S.X₃ ⟶ S.X₁) (n : ℤ) :
    (homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u ≫
        homMk s s (𝟙 S.X₁ + n • 𝟙 S.X₁) (𝟙 S.X₃) 0).τ₂ -
        (homMk s s (𝟙 S.X₁ + n • 𝟙 S.X₁) (𝟙 S.X₃) 0 ≫
          homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u).τ₂ =
      n • (S.g ≫ u ≫ S.f) := by
  rw [homMk_shear_dilation_middle_sub]
  simp only [Preadditive.comp_add, Category.comp_id, Preadditive.comp_zsmul,
    Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.zsmul_comp]
  abel

end CategoryTheory.ShortComplex.Splitting
