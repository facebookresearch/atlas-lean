/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFAffineFrame

open AlgebraicGeometry CategoryTheory

universe u

variable {X Y : Scheme.{u}} (π : Y ⟶ X)

private def trivialCocycle : Scheme.ScalarCocycle π where
  coeff _ _ _ := 1
  naturality _ _ _ _ := map_one _
  diagonal _ := rfl
  trans _ _ _ _ _ := one_mul _

example [Flat π] (y : Y) :
    ∃ (W : Scheme.{u}) (i : W ⟶ Y), IsOpenImmersion i ∧ y ∈ Set.range i ∧
      ∃ x : Γ(W, ⊤), IsUnit x ∧ ∀ {Z : Scheme.{u}} (a b : Z ⟶ W),
        (a ≫ i) ≫ π = (b ≫ i) ≫ π → a.appTop x = b.appTop x := by
  simpa [trivialCocycle] using (trivialCocycle π).exists_compatible_unit y
