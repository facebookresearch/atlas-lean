/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Contraction

open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V W : Family R}
    {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)
    {p : U.Hom W} {s : W.Hom U} (H : Interval.Contraction p s)

include H in
example (h : CategoryTheory.IsIso (P.comparison W)) : QuasiIso (P.comparison U) :=
  ConeExact.quasiIso fun i j t hi hj => H.transfer P hi hj (ConeExact.of_isIso _ i j t)
