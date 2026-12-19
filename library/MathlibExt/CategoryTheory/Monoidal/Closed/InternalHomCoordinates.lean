/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Uncurried coordinates of internal Hom operations

The canonical finite-product comparisons of the right adjoint `ihom A` are
used for product-valued families. Enriched composition is Mathlib's original
`MonoidalClosed.comp`; the parameter is retained in both evaluations.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.MonoidalClosed

open Category Limits MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- For a closed `A` in a Cartesian monoidal category, the canonical monoidal
structure of its right adjoint `ihom A`. Its product and unit comparisons
are the inverses of the chosen finite-product comparison maps. -/
@[implicit_reducible]
def ihomMonoidal (A : C) [Closed A] : (ihom A).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

/-- Use the canonical finite-product monoidal structure for the fixed right adjoint `ihom A`. -/
local instance (A : C) [Closed A] : (ihom A).Monoidal := ihomMonoidal A

/-- With only `A` closed, uncurrying the canonical product comparison of
families `f : W ⟶ [A, X]` and `g : W ⟶ [A, Y]` gives the pair of their
uncurried maps `A ⊗ W ⟶ X` and `A ⊗ W ⟶ Y`. -/
theorem uncurry_lift_ihom_μ {A W X Y : C} [Closed A]
    (f : W ⟶ (ihom A).obj X) (g : W ⟶ (ihom A).obj Y) :
    uncurry (lift f g ≫ Functor.LaxMonoidal.μ (ihom A) X Y) =
      lift (uncurry f) (uncurry g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, ← uncurry_natural_right]
    congr 1
    rw [Category.assoc, Functor.Monoidal.μ_fst, lift_fst]
  · rw [lift_snd, ← uncurry_natural_right]
    congr 1
    rw [Category.assoc, Functor.Monoidal.μ_snd, lift_snd]

/-- With only `X` and `Y` closed, uncurrying the enriched composite of
`f : A ⟶ [X, Y]` and `g : A ⟶ [Y, Z]` is the composite
`(uncurry f, snd X A) ≫ uncurry g`. The first family is applied first and
both evaluations retain the same parameter in `A`. -/
theorem uncurry_lift_comp {A X Y Z : C} [Closed X] [Closed Y]
    (f : A ⟶ (ihom X).obj Y) (g : A ⟶ (ihom Y).obj Z) :
    uncurry (lift f g ≫ comp X Y Z) =
      lift (uncurry f) (snd X A) ≫ uncurry g := by
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq]
  simp only [uncurry_eq]
  have hpair : X ◁ lift f g =
      lift (fst X A) (lift (snd X A ≫ f) (snd X A ≫ g)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hpair]
  have hxf : X ◁ f = lift (fst X A) (snd X A ≫ f) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, lift_lift_associator_inv, lift_whiskerRight_assoc,
    hxf, ← lift_whiskerLeft_assoc]
  rfl

end CategoryTheory.MonoidalClosed
