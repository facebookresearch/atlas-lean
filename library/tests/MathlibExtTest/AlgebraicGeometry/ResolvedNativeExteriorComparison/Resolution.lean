/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Resolution

open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V : Family R}
    {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)

example (n) : Function.Exact (U.cover.inclusion.val.app n).hom (U.cover.val.app n).hom :=
  U.cover.inclusion_exact n

example (h : V.Flat)
    (h₀ : ConeExact (P.comparison (Family.free R (Family.simplices U.dimension))) (-1) 0 1) :
    ConeExact (P.comparison U) (-1) 0 1 :=
  P.descend h U.cover U.cover_surjective _ _ _ h₀
    (ConeExact.of_zero (P.tensor_pos (by decide)) (Moore.pos (by decide)))
