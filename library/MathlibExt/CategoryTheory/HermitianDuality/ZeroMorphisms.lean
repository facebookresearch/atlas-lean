/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.HermitianDuality
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Zero pairs of adjointable maps

For an ambient category `C` with zero morphisms, a functor `D : Cᵒᵖ ⥤ C`
preserving zero morphisms, and a natural map `δ : 𝟭 C ⟶ D.rightOp ⋙ D`,
the zero morphism between Hermitian objects is the pair of zero ambient maps.
A composite vanishes exactly when both its forward and adjoint composites vanish.
No zero object or preadditive structure is required.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.HermitianDuality.HermitianObject

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Cᵒᵖ ⥤ C} {δ : 𝟭 C ⟶ D.rightOp ⋙ D} [D.PreservesZeroMorphisms]

namespace Hom

variable {X Y Z : HermitianObject D δ}

/-- If `C` has zero morphisms and `D` preserves them, the pair `(0, 0)` satisfies
the adjoint equation and defines zero in `X ⟶ Y`. -/
instance (X Y : HermitianObject D δ) : Zero (X ⟶ Y) :=
  ⟨{ hom := 0, adjoint := 0, relation := by simp }⟩

/-- The forward map of a zero pair is zero. -/
@[simp]
theorem zero_hom (X Y : HermitianObject D δ) : (0 : X ⟶ Y).hom = 0 := rfl

/-- The adjoint of a zero pair is zero. -/
@[simp]
theorem zero_adjoint (X Y : HermitianObject D δ) : (0 : X ⟶ Y).adjoint = 0 := rfl

end Hom

/-- If `C` has zero morphisms and `D : Cᵒᵖ ⥤ C` preserves them, the pairs `(0, 0)` give
`HasZeroMorphisms (HermitianObject D δ)` for natural `δ : 𝟭 C ⟶ D.rightOp ⋙ D`.
For every adjointable pair `f`, `f ≫ 0 = 0` and `0 ≫ f = 0`; no zero object or
preadditive structure is assumed. -/
instance : HasZeroMorphisms (HermitianObject D δ) where
  zero X Y := inferInstance
  comp_zero f Z := Hom.ext (by simp) (by simp)
  zero_comp X {Y Z} f := Hom.ext (by simp) (by simp)

namespace Hom

variable {X Y Z : HermitianObject D δ}

/-- Swapping the zero pair gives `(0 : X ⟶ Y).dagger = (0 : Y ⟶ X)`. -/
@[simp]
theorem dagger_zero (X Y : HermitianObject D δ) :
    (0 : X ⟶ Y).dagger = (0 : Y ⟶ X) :=
  ext rfl rfl

/-- For zero-preserving `D` and `C` with zero morphisms,
`f ≫ g = 0` iff `f.hom ≫ g.hom = 0` and `g.adjoint ≫ f.adjoint = 0`. -/
theorem comp_eq_zero_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = 0 ↔ f.hom ≫ g.hom = 0 ∧ g.adjoint ≫ f.adjoint = 0 := by
  constructor
  · intro h
    exact ⟨congrArg Hom.hom h, congrArg Hom.adjoint h⟩
  · rintro ⟨h, h'⟩
    exact ext h h'

end Hom

/-- For zero-preserving `D` and `C` with zero morphisms, `forget D δ` sends the zero pair
to its zero forward map and hence preserves zero morphisms. -/
instance : (forget D δ).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- For zero-preserving `D` and `C` with zero morphisms, `daggerFunctor D δ` swaps the zero pair
with itself and hence preserves zero morphisms. -/
instance : (daggerFunctor D δ).PreservesZeroMorphisms where
  map_zero X Y := Hom.dagger_zero Y.unop X.unop

end CategoryTheory.HermitianDuality.HermitianObject
