/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Generators

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} (M : SimplicialDRModel R)
    {n m : SimplexCategoryᵒᵖ}

example (f : n ⟶ m) (a : R.obj n) (b : Fin 3 → R.obj n) :
    Forms.pull M 2 f (a • (show Forms.Term R 2 n from formGenerator R 2 n b)) =
      R.map f a • (show Forms.Term R 2 m from formGenerator R 2 m (fun i => R.map f (b i))) := by
  rw [Forms.pull_smul, Forms.pull_generator]

example (h : IsAlgebraCofibrant R) :
    Module.Flat (R.obj n) ((Forms.family M 1).val.obj n) :=
  Forms.flat M h n
