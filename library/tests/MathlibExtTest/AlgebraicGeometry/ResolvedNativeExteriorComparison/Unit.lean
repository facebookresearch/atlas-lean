/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Unit

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V W : Family R}
    {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)
example : QuasiIso (P.relative V.left).lift := by
  have := P.regular_isIso
  infer_instance

example (x : (P.tensor U).X 1) : x = 0 :=
  P.tensor_pos (by decide) x
