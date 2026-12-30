/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.CountableExt
public import MathlibExt.CategoryTheory.Triangulated.HomBijective
public import MathlibExt.CategoryTheory.Triangulated.IteratedCone

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tests for the comparison tools in derived categories

An exact sequence bounds the dimension of its middle term. The identity functor is bijective on all
morphisms, so every object belongs to its class `homBijective`. The iterated cone along the empty
list is the complex itself.
-/

public section

open CategoryTheory CategoryTheory.Limits Cardinal
open MathlibExt.CategoryTheory.CountableExt MathlibExt.CategoryTheory.Triangulated

namespace MathlibExtTest.CategoryTheory.CountableExt

/-- The middle term of the split sequence `0 → V → V × W → W → 0`. -/
example {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
    (hV : Module.rank ℚ V ≤ ℵ₀) (hW : Module.rank ℚ W ≤ ℵ₀) : Module.rank ℚ (V × W) ≤ ℵ₀ :=
  rank_le_aleph0_of_exact (LinearMap.inl ℚ V W) (LinearMap.snd ℚ V W)
    (fun x hx ↦ ⟨x.1, Prod.ext rfl (Eq.symm hx)⟩) hV hW

universe v u

/-- Every object belongs to the class of the identity functor. -/
example {C : Type u} [Category.{v} C] [HasShift C ℤ] (A B : C) : homBijective (𝟭 C) A B :=
  (homBijective_iff _ _ _).2 fun _ ↦ Function.bijective_id

/-- A functor that is bijective on the morphisms from `A` to all shifts of `B` is so on the
morphisms from `A` to `B`. -/
example {C D : Type u} [Category.{v} C] [Category.{v} D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D)
    {A B : C} (h : homBijective F A B) (g : F.obj A ⟶ F.obj B) : ∃! f : A ⟶ B, F.map f = g :=
  h.bijective.existsUnique g

/-- The iterated cone along the empty list is the complex itself. -/
example {C : Type u} [Category.{v} C] [Abelian C] {ι : Type} (T : ι → C ⥤ C)
    [∀ i, (T i).Additive] (η : ∀ i, 𝟭 C ⟶ T i) (K : CochainComplex C ℤ) :
    iteratedCone T η [] K = K :=
  iteratedCone_nil T η K

end MathlibExtTest.CategoryTheory.CountableExt
