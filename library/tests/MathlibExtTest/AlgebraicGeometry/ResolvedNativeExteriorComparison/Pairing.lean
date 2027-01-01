/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Pairing

open Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V W : Family R}
    (b : Pairing U V W) (n : SimplexCategoryᵒᵖ)

example (x : U.val.obj n) (y : V.val.obj n) :
    b.presentation.π.app n
      ((show b.presentation.A.obj n from b.presentation.i.app n x) *
       (show b.presentation.A.obj n from b.presentation.j.app n y)) = b.app n x y := by
  rw [b.presentation.mul, b.presentation.retract]

example (a : R.obj n) (x : U.val.obj n) (y : V.val.obj n) :
    (show b.presentation.A.obj n from b.presentation.i.app n (a • x)) *
        (show b.presentation.A.obj n from b.presentation.j.app n y) =
      (show b.presentation.A.obj n from b.presentation.i.app n x) *
        (show b.presentation.A.obj n from b.presentation.j.app n (a • y)) := by
  rw [← b.presentation.mul_s, ← b.presentation.s_mul, mul_assoc]
