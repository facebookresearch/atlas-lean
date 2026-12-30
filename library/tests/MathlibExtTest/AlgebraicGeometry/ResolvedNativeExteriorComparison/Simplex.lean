/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Simplex

open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {V : Family R}
    {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)

example (h : V.Flat) : QuasiIso (P.comparison V) :=
  P.comparison_quasiIso h V

example (h : V.Flat) (i : ℤ) : QuasiIsoAt (P.comparison (Interval.line R)) i :=
  (P.comparison_quasiIso h _).quasiIsoAt i
