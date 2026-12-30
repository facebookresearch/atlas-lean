/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} (M : SimplicialDRModel R)
    {n m : SimplexCategoryᵒᵖ}

example (f : n ⟶ m) (x y : (Forms.family M 1).val.obj n) :
    Forms.pull M 2 f (Forms.equiv M 2 n ((Forms.project M).val.app n
      (((Forms.family M 1).tmul (Forms.family M 1)).app n x y))) =
    exteriorPower.wedge (R.obj m) (Ω[R.obj m⁄k]) 1 1
      (Forms.equiv M 1 m ((Forms.family M 1).val.map f x))
      (Forms.equiv M 1 m ((Forms.family M 1).val.map f y)) := by
  rw [← Forms.equiv_map, ← (Forms.project M).val.naturality_apply,
    ((Forms.family M 1).tmul (Forms.family M 1)).natural, Forms.project_apply]
