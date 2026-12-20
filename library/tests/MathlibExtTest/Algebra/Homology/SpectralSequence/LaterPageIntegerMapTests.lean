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

import MathlibExt.Algebra.Homology.SpectralSequence.LaterPageMapEquality
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Integer page-map equality from a negative starting page

The spectral sequence has ℤ in every integer degree, zero differentials and native
zero-differential successor homology coordinates. Two actual morphisms are constructed
as identity plus identity and as twice the identity. Their page maps agree at page −1;
the general API propagates this to every later page, including a zero-step offset. The
resulting page-3 component sends the integer unit to 2 and differs from the identity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace LaterPageIntegerMapTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev shape (_ : ℤ) := ComplexShape.up ℤ

private def K : CochainComplex C ℤ where
  X _ := Z
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev S : SpectralSequence C shape (-2) where
  page _ _ := K
  iso _ _ p _ _ :=
    (ShortComplex.HomologyData.ofZeros (K.sc p) rfl rfl).left.homologyIso

private abbrev α : S ⟶ S where
  hom r hr := 𝟙 (S.page r hr) + 𝟙 (S.page r hr)
  comm r r' p h hr := by
    change HomologicalComplex.homologyMap (𝟙 K + 𝟙 K) p ≫ (S.iso r r' p h hr).hom =
      (S.iso r r' p h hr).hom ≫ (𝟙 _ + 𝟙 _)
    simp only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id,
      CategoryTheory.Preadditive.add_comp, CategoryTheory.Preadditive.comp_add,
      Category.id_comp, Category.comp_id]

private abbrev β : S ⟶ S where
  hom r hr := 2 • 𝟙 (S.page r hr)
  comm r r' p h hr := by
    change HomologicalComplex.homologyMap (2 • 𝟙 K) p ≫ (S.iso r r' p h hr).hom =
      (S.iso r r' p h hr).hom ≫ (2 • 𝟙 _)
    simp only [two_nsmul, HomologicalComplex.homologyMap_add,
      HomologicalComplex.homologyMap_id, CategoryTheory.Preadditive.add_comp,
      CategoryTheory.Preadditive.comp_add, Category.id_comp, Category.comp_id]

private theorem firstEqual : α.hom (-1) (by omega) = β.hom (-1) (by omega) := by
  change 𝟙 K + 𝟙 K = 2 • 𝟙 K
  exact (two_nsmul (𝟙 K)).symm

example : α.hom 0 (by omega) = β.hom 0 (by omega) :=
  CategoryTheory.SpectralSequence.Hom.hom_eq_successor_of_hom_eq firstEqual

example : α.hom (-1 + (0 : ℕ)) (by omega) = β.hom (-1 + (0 : ℕ)) (by omega) :=
  CategoryTheory.SpectralSequence.Hom.hom_eq_at_later_page firstEqual (by omega)

example : α.hom (-1 + (5 : ℕ)) (by omega) = β.hom (-1 + (5 : ℕ)) (by omega) :=
  CategoryTheory.SpectralSequence.Hom.hom_eq_at_later_page firstEqual (by omega)

example : α.hom 3 (by omega) = β.hom 3 (by omega) :=
  CategoryTheory.SpectralSequence.Hom.hom_eq_at_later_page firstEqual (by omega)

example : (α.hom 3 (by omega)).f (-4) = (β.hom 3 (by omega)).f (-4) :=
  HomologicalComplex.congr_hom
    (CategoryTheory.SpectralSequence.Hom.hom_eq_at_later_page firstEqual
      (r := 3) (by omega)) (-4)

example : ((β.hom 3 (by omega)).f (-4)).hom (1 : ℤ) = (2 : ℤ) := by
  have he := HomologicalComplex.congr_hom
    (CategoryTheory.SpectralSequence.Hom.hom_eq_at_later_page firstEqual
      (r := 3) (by omega)) (-4)
  rw [← he]
  change (1 : ℤ) + 1 = 2
  rfl

example : (β.hom 3 (by omega)).f (-4) ≠ 𝟙 Z := by
  intro h
  have he := HomologicalComplex.congr_hom
    (CategoryTheory.SpectralSequence.Hom.hom_eq_at_later_page firstEqual
      (r := 3) (by omega)) (-4)
  have hx := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) (he.trans h)
  change (1 : ℤ) + 1 = 1 at hx
  exact (by decide : (2 : ℤ) ≠ 1) hx

end LaterPageIntegerMapTests
