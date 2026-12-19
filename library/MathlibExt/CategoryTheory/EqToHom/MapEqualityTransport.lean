/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado

module

public import Mathlib.CategoryTheory.EqToHom

@[expose] public section

set_option autoImplicit false
universe u v
open CategoryTheory

namespace CategoryTheory.MapEqualityTransport

variable {C : Type u} [Category.{v} C]

/-- Whole original arrow HEq transports both explicit object endpoints at once. -/
theorem square {X Y X' Y' : C} (eX : X' = X) (eY : Y' = Y)
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : HEq g f) :
    g ≫ eqToHom eY = eqToHom eX ≫ f := by
  subst X'
  subst Y'
  have hf : g = f := eq_of_heq h
  subst g
  simp

end CategoryTheory.MapEqualityTransport
