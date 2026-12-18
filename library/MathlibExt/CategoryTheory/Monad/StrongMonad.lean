/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# Strong monads

A strong monad over a category with chosen finite products is a monad equipped with a
tensorial strength `t A B : A ⨯ T.obj B ⟶ T.obj (A ⨯ B)`, natural in both arguments and
satisfying Moggi's four laws for the terminal unit, associativity, monad unit, and
multiplication. The strength lets a computation use a value from its context.

## Main definitions

* `CategoryTheory.IsStrongMonad`: the predicate on a monad and a family of morphisms that holds
  exactly when the family is natural and satisfies the four laws.

## Implementation notes

* The predicate is defined as the conjunction of the five conditions, so its characterization
  holds by `Iff.rfl`.
-/

@[expose] public section

namespace CategoryTheory

universe v u

/-- **Strong monad.** Over a category `C` with chosen finite products (terminal object `⊤_ C`
and binary products `A ⨯ B`), a monad `M = (T, η, μ)` with a family
`t A B : A ⨯ T.obj B ⟶ T.obj (A ⨯ B)` is strong when `t` is natural in `A` and `B` and
satisfies the four tensorial-strength laws. Naturality:
`prod.map f (T.map g) ≫ t A' B' = t A B ≫ T.map (prod.map f g)`. Terminal unit:
`t (⊤_ C) A ≫ T.map (leftUnitor A).hom = (leftUnitor (T.obj A)).hom`. Associativity:
`t (A ⨯ B) D ≫ T.map (associator A B D).hom =
(associator A B (T.obj D)).hom ≫ prod.map (𝟙 A) (t B D) ≫ t A (B ⨯ D)`. Monad unit:
`prod.map (𝟙 A) (η.app B) ≫ t A B = η.app (A ⨯ B)`. Multiplication:
`prod.map (𝟙 A) (μ.app B) ≫ t A B =
t A (T.obj B) ≫ T.map (t A B) ≫ μ.app (A ⨯ B)`.

Source: Eugenio Moggi, *Notions of computation and monads*, Information and Computation
93(1):55–92 (1991), Section 3, Remark 3.1, Definition 3.2, Remark 3.3 and Example 3.5,
<https://doi.org/10.1016/0890-5401(91)90052-4>. -/
def IsStrongMonad (C : Type u) [Category.{v} C] [Limits.HasTerminal C]
    [Limits.HasBinaryProducts C] :
    { P : (M : Monad C) →
        (∀ A B : C, A ⨯ M.toFunctor.obj B ⟶ M.toFunctor.obj (A ⨯ B)) → Prop //
      ∀ M t, P M t ↔
        (∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
          Limits.prod.map f (M.toFunctor.map g) ≫ t A' B' =
            t A B ≫ M.toFunctor.map (Limits.prod.map f g)) ∧
        (∀ A : C, t (⊤_ C) A ≫ M.toFunctor.map (Limits.prod.leftUnitor A).hom =
          (Limits.prod.leftUnitor (M.toFunctor.obj A)).hom) ∧
        (∀ A B D : C, t (A ⨯ B) D ≫
            M.toFunctor.map (Limits.prod.associator A B D).hom =
          (Limits.prod.associator A B (M.toFunctor.obj D)).hom ≫
            Limits.prod.map (𝟙 A) (t B D) ≫ t A (B ⨯ D)) ∧
        (∀ A B : C, Limits.prod.map (𝟙 A) (M.η.app B) ≫ t A B =
          M.η.app (A ⨯ B)) ∧
        ∀ A B : C, Limits.prod.map (𝟙 A) (M.μ.app B) ≫ t A B =
          t A (M.toFunctor.obj B) ≫ M.toFunctor.map (t A B) ≫ M.μ.app (A ⨯ B) } :=
  ⟨fun M t =>
    (∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      Limits.prod.map f (M.toFunctor.map g) ≫ t A' B' =
        t A B ≫ M.toFunctor.map (Limits.prod.map f g)) ∧
    (∀ A : C, t (⊤_ C) A ≫ M.toFunctor.map (Limits.prod.leftUnitor A).hom =
      (Limits.prod.leftUnitor (M.toFunctor.obj A)).hom) ∧
    (∀ A B D : C, t (A ⨯ B) D ≫ M.toFunctor.map (Limits.prod.associator A B D).hom =
      (Limits.prod.associator A B (M.toFunctor.obj D)).hom ≫
        Limits.prod.map (𝟙 A) (t B D) ≫ t A (B ⨯ D)) ∧
    (∀ A B : C, Limits.prod.map (𝟙 A) (M.η.app B) ≫ t A B = M.η.app (A ⨯ B)) ∧
    ∀ A B : C, Limits.prod.map (𝟙 A) (M.μ.app B) ≫ t A B =
      t A (M.toFunctor.obj B) ≫ M.toFunctor.map (t A B) ≫ M.μ.app (A ⨯ B),
    fun _ _ => Iff.rfl⟩

end CategoryTheory
