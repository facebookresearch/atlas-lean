/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Action

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} (M : SimplicialDRModel R)

example (N : ShuffleAlgebraFunctor k) (W W' : NormalizedFormWedge M) : W.map = W'.map :=
  (Forms.wedge_eq M N W).trans (Forms.wedge_eq M N W').symm
