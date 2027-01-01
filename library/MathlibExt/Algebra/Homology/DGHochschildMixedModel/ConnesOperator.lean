/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The Connes composite in a preadditive category

The Connes composite is `N ≫ s ≫ (𝟙 _ - t)`. Two consecutive composites compose to zero if the
next norm `P` absorbs the intermediate rotation: `t ≫ P = P`.

For consecutive full boundaries `b, b'` and interior boundaries `c, c'`, the composites
anticommute with the full boundary if `(𝟙 _ - v) ≫ b' = c' ≫ (𝟙 _ - t)`, `b ≫ P = N ≫ c`,
`s' ≫ c' + c ≫ s = 𝟙 _` and `N ≫ (𝟙 _ - t) = 0`.
-/

@[expose] public section

namespace MathlibExt.Algebra.Homology.DGHochschildMixedModel

open _root_.CategoryTheory Preadditive Limits

variable {C : Type*} [Category* C] [Preadditive C] {X Y Z : C}

/-- Attach the parity sign of an index to a morphism. -/
@[simp] def signedMap (j : ℕ) (f : X ⟶ Y) : X ⟶ Y := (-1 : ℤ) ^ j • f

/-- Connes' operator: apply the norm, insert the unit, and subtract the rotated result. -/
@[simp] def connesComposite (N : X ⟶ X) (s : X ⟶ Y) (t : Y ⟶ Y) : X ⟶ Y :=
  N ≫ s ≫ (𝟙 Y - t)

/-- The two middle factors cancel when the next norm absorbs the rotation. -/
theorem connesComposite_sq (N : X ⟶ X) (s : X ⟶ Y) (t P : Y ⟶ Y) (s' : Y ⟶ Z) (v : Z ⟶ Z)
    (h : t ≫ P = P) : connesComposite N s t ≫ connesComposite P s' v = 0 := by
  simp only [connesComposite, Category.assoc, sub_comp, Category.id_comp, reassoc_of% h,
    sub_self, comp_zero]

/-- The contraction of the interior boundary gives anticommutation with the full boundary. -/
theorem connesComposite_anticomm (P : X ⟶ X) (N t : Y ⟶ Y) (v : Z ⟶ Z)
    (s : X ⟶ Y) (s' : Y ⟶ Z) (b c : Y ⟶ X) (b' c' : Z ⟶ Y)
    (hr : (𝟙 _ - v) ≫ b' = c' ≫ (𝟙 _ - t)) (hn : b ≫ P = N ≫ c)
    (hc : s' ≫ c' + c ≫ s = 𝟙 _) (hz : N ≫ (𝟙 _ - t) = 0) :
    connesComposite N s' v ≫ b' + b ≫ connesComposite P s t = 0 := by
  simp only [connesComposite, Category.assoc, hr, reassoc_of% hn]
  rw [← comp_add, ← Category.assoc s', ← Category.assoc c, ← add_comp, hc, Category.id_comp, hz]

end MathlibExt.Algebra.Homology.DGHochschildMixedModel
