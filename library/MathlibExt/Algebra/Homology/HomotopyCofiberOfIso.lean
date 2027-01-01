/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Contracting the native cofiber of an isomorphism

The contracting homotopy uses the target projection, the inverse chain
map, and the shifted source inclusion. It applies to translation-shaped
complexes, including the bidegree shape of a homology spectral sequence.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex.homotopyCofiber

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G : HomologicalComplex C c} (f : F ⟶ G) [IsIso f]
  (hPrev : ∀ i : ι, ∃ j : ι, c.Rel j i) (hNext : ∀ i : ι, ∃ j : ι, c.Rel i j)

/-- The native homotopy cofiber of a chain isomorphism is contractible. -/
def homotopyIdZeroOfIso : Homotopy (𝟙 (homotopyCofiber f)) 0 where
  hom i j := if hji : c.Rel j i then sndX f i ≫ (inv f).f i ≫ inlX f i j hji else 0
  zero i j hji := dite_eq_right hji
  comm i := by
    obtain ⟨j, hij⟩ := hNext i
    obtain ⟨k, hki⟩ := hPrev i
    have hinv (a : ι) : f.f a ≫ (inv f).f a = 𝟙 (F.X a) :=
      HomologicalComplex.congr_hom (IsIso.hom_inv_id f) a
    have hhom (a : ι) : (inv f).f a ≫ f.f a = 𝟙 (G.X a) :=
      HomologicalComplex.congr_hom (IsIso.inv_hom_id f) a
    have hc : G.d i j ≫ (inv f).f j = (inv f).f i ≫ F.d i j := ((inv f).comm i j).symm
    rw [dNext_eq _ hij, prevD_eq _ hki]
    simp only [dite_eq_left hij, dite_eq_left hki, HomologicalComplex.id_f,
      HomologicalComplex.zero_f, add_zero]
    apply ext_to_X f i j hij
    · have h₁ : (homotopyCofiber f).d i j ≫ sndX f j ≫ (inv f).f j =
          fstX f i j hij + sndX f i ≫ (inv f).f i ≫ F.d i j := by
        change d f i j ≫ sndX f j ≫ (inv f).f j = _
        simp only [d_sndX_assoc f i j hij, Preadditive.add_comp, Category.assoc,
          hinv, Category.comp_id, hc]
      have h₂ : inlX f i k hki ≫ (homotopyCofiber f).d k i ≫ fstX f i j hij = -F.d i j := by
        change inlX f i k hki ≫ d f k i ≫ fstX f i j hij = _
        simp only [d_fstX f k i j hki hij, Preadditive.neg_comp, Preadditive.comp_neg,
          inlX_fstX_assoc f i k hki, Category.id_comp]
      simp only [Preadditive.add_comp, Category.id_comp, Category.assoc, inlX_fstX,
        Category.comp_id, h₁, h₂, Preadditive.comp_neg, add_neg_cancel_right]
    · have h₃ : inlX f i k hki ≫ (homotopyCofiber f).d k i ≫ sndX f i = f.f i := by
        change inlX f i k hki ≫ d f k i ≫ sndX f i = _
        simp only [d_sndX f k i hki, Preadditive.comp_add, inlX_fstX_assoc f i k hki,
          inlX_sndX_assoc f i k hki, Category.id_comp, zero_comp, add_zero]
      simp only [Preadditive.add_comp, Category.id_comp, Category.assoc, inlX_sndX,
        comp_zero, zero_add, h₃, hhom, Category.comp_id]

include hPrev hNext in
/-- The native cofiber of an isomorphism has zero homology at every index. -/
theorem isZero_homology_of_iso (i : ι) : IsZero ((homotopyCofiber f).homology i) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] using
    (homotopyIdZeroOfIso f hPrev hNext).homologyMap_eq i

end HomologicalComplex.homotopyCofiber
