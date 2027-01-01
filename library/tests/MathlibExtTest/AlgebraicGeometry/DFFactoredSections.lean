/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFFactoredSections

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry
open AlgebraicLineBundleFamilies GeometricHiggsFamilies NativeTensorComparisons

universe u

open TestSection

example {X Y Z R : Scheme.{u}} {p : Y ⟶ X} {L : X.Modules}
    (a : Z ⟶ Y) (g : R ⟶ Z) (s : TestSection L p) :
    res g rfl (factor p a rfl (res a rfl s)) =
      eval (g ≫ a) le_rfl s := by
  rw [factor_res]
  exact res_eval g (rfl : g ≫ a = _) (U := ⊤) (L := (pullback p).obj L) le_rfl s
