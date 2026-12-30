/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.RightDerivedPlus

/-!
# Tests for the δ-functor of a bounded-below right derived functor
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace MathlibExtTest.CategoryTheory.Abelian.DeltaFunctor.RightDerivedPlus

universe v₁ v₂ u₁ u₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  [EnoughInjectives C] {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive]

/-- The right derived functors of positive degree of the identity functor vanish on injective
objects. -/
example (n : ℕ) (X : C) [Injective X] : IsZero ((derivedH (𝟭 C) ((n + 1 : ℕ) : ℤ)).obj X) :=
  isZero_derivedH_succ_of_injective (𝟭 C) n X

/-- The term of degree zero of the δ-functor of the identity functor is the identity functor. -/
example : (derivedDeltaFunctor (𝟭 C)).T 0 ≅ 𝟭 C := derivedDeltaFunctorZeroIso (𝟭 C)

/-- The right derived functor vanishes in degree `-1`. -/
example (X : C) : IsZero ((derivedH F (-1)).obj X) := isZero_derivedH_of_neg F (by decide) X

end MathlibExtTest.CategoryTheory.Abelian.DeltaFunctor.RightDerivedPlus
