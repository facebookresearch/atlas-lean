/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Balanced

open CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)

universe u

variable {k : Type u} [CommRing k] {X Y S : Cochains k} (R : X ⊗ S ⟶ X) (L : S ⊗ Y ⟶ Y)

example (i : ℤ) (x : X.X i) (a : S.X 0) (y : Y.X (-i)) :
    Balanced.pair R L (add_neg_cancel i) (R.f i (tensorElement X S (add_zero i) x a)) y =
      Balanced.pair R L (add_neg_cancel i) x (L.f (-i) (tensorElement S Y (zero_add _) a y)) :=
  Balanced.pair_balance R L (add_zero i) (zero_add _) _ x a y

example : ∃ b : Balanced.Pairing R L (Balanced.obj R L), b.lift = 𝟙 _ := by
  let b : Balanced.Pairing R L (Balanced.obj R L) :=
    { map := fun h => Balanced.pair R L h
      balance := by
        intro t p q r i j h e w x a y
        exact Balanced.pair_balance R L h e w x a y
      comm := fun h x y => Balanced.d_pair R L h x y }
  refine ⟨b, ?_⟩
  ext1 i
  apply Balanced.hom_ext R L
  intro p q h x y
  exact b.lift_pair h x y
