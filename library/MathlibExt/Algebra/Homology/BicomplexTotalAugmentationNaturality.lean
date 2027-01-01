/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import MathlibExt.Algebra.Homology.TensorSignsDownInt

/-!
# Naturality from the coordinates of an integer total augmentation

The original total map commutes with augmentations whose zero-row coordinates
commute and whose other coordinates vanish.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The square on the zero row determines the square on the total complexes
when both supplied augmentations vanish on every nonzero row. -/
theorem total_map_augmentation_naturality_of_coordinates
    {K L : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    [K.HasTotal (ComplexShape.down ℤ)] [L.HasTotal (ComplexShape.down ℤ)]
    {A B : ChainComplex C ℤ} (φ : K ⟶ L) (f : A ⟶ B)
    (u : K.total (ComplexShape.down ℤ) ⟶ A) (v : L.total (ComplexShape.down ℤ) ⟶ B)
    (α : K.flip.X 0 ⟶ A) (β : L.flip.X 0 ⟶ B)
    (hu : ∀ p : ℤ, K.ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫ u.f p = α.f p)
    (hv : ∀ p : ℤ, L.ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫ v.f p = β.f p)
    (huz : ∀ p q : ℤ, q ≠ 0 →
      K.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl ≫ u.f (p + q) = 0)
    (hvz : ∀ p q : ℤ, q ≠ 0 →
      L.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl ≫ v.f (p + q) = 0)
    (hφ : ∀ p : ℤ, (φ.f p).f 0 ≫ β.f p = α.f p ≫ f.f p) :
    total.map φ (ComplexShape.down ℤ) ≫ v = u ≫ f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext (K := K) (ComplexShape.down ℤ)
  intro p q hpq
  simp only [HomologicalComplex.comp_f]
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map K L φ (ComplexShape.down ℤ) p q n hpq]
  change p + q = n at hpq
  by_cases hq : q = 0
  · subst q
    have hn : n = p := by simpa only [add_zero] using hpq.symm
    subst hn
    rw [Category.assoc, hv n, ← Category.assoc, hu n]
    exact hφ n
  · subst n
    rw [Category.assoc, hvz p q hq, comp_zero, ← Category.assoc, huz p q hq, zero_comp]

end HomologicalComplex₂
