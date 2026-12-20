/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.BicomplexTotalAugmentationInt
public import Mathlib.Algebra.Homology.Additive
public import Lean.Elab.Tactic.Omega

/-!
# Uniqueness and additivity of the integer total augmentation

The integer total augmentation is determined by its restrictions to the
resolution-degree-zero and nonzero diagonal summands. These coordinates
prove uniqueness, postcomposition, zero and addition laws for that map.
The row chain map and its vertical boundary condition are retained.
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The integer total augmentation is determined by its zero and nonzero row coordinates. -/
theorem totalAugmentationDownInt_unique
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) [B.HasTotal (ComplexShape.down ℤ)]
    (g : B.total (ComplexShape.down ℤ) ⟶ K)
    (h0 : ∀ p : ℤ, B.ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫ g.f p = a.f p)
    (hne : ∀ p q : ℤ, q ≠ 0 →
      B.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl ≫ g.f (p + q) = 0) :
    g = B.totalAugmentationDownInt K a (by
      intro p
      exact congrArg (fun f : B.flip.X 1 ⟶ K => f.f p) ha) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext (K := B) (c₁₂ := ComplexShape.down ℤ)
  intro p q hpq
  change p + q = n at hpq
  by_cases hq : q = 0
  · subst q
    obtain rfl : p = n := by omega
    simpa only [totalAugmentationDownInt] using
      (h0 p).trans (ι_totalAugmentationComponentDownInt_zero B K a p).symm
  · obtain rfl : n = p + q := hpq.symm
    exact (hne p q hq).trans
      (ι_totalAugmentationComponentDownInt_ne_zero B K a p q (p + q) rfl hq).symm

/-- Postcomposing the row map postcomposes its integer total augmentation. -/
theorem totalAugmentationDownInt_comp
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K L : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) (f : K ⟶ L)
    [B.HasTotal (ComplexShape.down ℤ)] :
    B.totalAugmentationDownInt K a (by
        intro p
        exact congrArg (fun g : B.flip.X 1 ⟶ K => g.f p) ha) ≫ f =
      B.totalAugmentationDownInt L (a ≫ f) (by
        intro p
        exact congrArg (fun g : B.flip.X 1 ⟶ L => g.f p)
          (show B.flip.d 1 0 ≫ (a ≫ f) = 0 by
            rw [← Category.assoc, ha, zero_comp])) := by
  have h := HomologicalComplex₂.totalAugmentationDownInt_naturality
    (K := B) (A := K) (α := a) (L := B) (B := L) (a ≫ f)
    (by
      intro p
      exact congrArg (fun g : B.flip.X 1 ⟶ K => g.f p) ha)
    (by
      intro p
      exact congrArg (fun g : B.flip.X 1 ⟶ L => g.f p)
        (show B.flip.d 1 0 ≫ (a ≫ f) = 0 by
          rw [← Category.assoc, ha, zero_comp]))
    (𝟙 B) f (by
      dsimp only [HomologicalComplex₂.flipFunctor]
      change (𝟙 (B.flip.X 0)) ≫ (a ≫ f) = a ≫ f
      exact Category.id_comp _)
  simpa only [HomologicalComplex₂.total.map_id, Category.id_comp] using h.symm

/-- The zero row map has zero integer total augmentation. -/
theorem totalAugmentationDownInt_zero
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) [B.HasTotal (ComplexShape.down ℤ)] :
    B.totalAugmentationDownInt K 0 (by intro p; exact Limits.comp_zero) = 0 := by
  symm
  apply totalAugmentationDownInt_unique B K 0 (by exact Limits.comp_zero) 0
  · intro p
    simp <;> rfl
  · intro p q hq
    simp <;> rfl

/-- Adding the row maps adds their integer total augmentations. -/
theorem totalAugmentationDownInt_add
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a b : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) (hb : B.flip.d 1 0 ≫ b = 0)
    [B.HasTotal (ComplexShape.down ℤ)] :
    B.totalAugmentationDownInt K (a + b) (by
        intro p
        exact congrArg (fun f : B.flip.X 1 ⟶ K => f.f p)
          (show B.flip.d 1 0 ≫ (a + b) = 0 by
            rw [Preadditive.comp_add, ha, hb, add_zero])) =
      B.totalAugmentationDownInt K a (by
          intro p
          exact congrArg (fun f : B.flip.X 1 ⟶ K => f.f p) ha) +
        B.totalAugmentationDownInt K b (by
          intro p
          exact congrArg (fun f : B.flip.X 1 ⟶ K => f.f p) hb) := by
  symm
  apply totalAugmentationDownInt_unique B K (a + b)
    (by rw [Preadditive.comp_add, ha, hb, add_zero])
  · intro p
    change B.ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫
      (B.totalAugmentationComponentDownInt K a p +
        B.totalAugmentationComponentDownInt K b p) = a.f p + b.f p
    rw [Preadditive.comp_add, ι_totalAugmentationComponentDownInt_zero,
      ι_totalAugmentationComponentDownInt_zero] <;> rfl
  · intro p q hq
    change B.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl ≫
      (B.totalAugmentationComponentDownInt K a (p + q) +
        B.totalAugmentationComponentDownInt K b (p + q)) = 0
    rw [Preadditive.comp_add,
      ι_totalAugmentationComponentDownInt_ne_zero B K a p q (p + q) rfl hq,
      ι_totalAugmentationComponentDownInt_ne_zero B K b p q (p + q) rfl hq, add_zero]

end HomologicalComplex₂
