/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.DerivedPrestackMapping

/-!
# Wanted injectively fibrant replacement of algebra prestacks

For an algebra-indexed diagram of simplicial sets, choose an injectively fibrant model
and an objectwise weak equivalence into it. Both the indexing objects and the simplicial
values lie in universe `u + 1`.
-/

open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping

universe u

/-- Choose the standard actual injective diagram replacement. -/
def_wanted algebra_prestack_fibrant_replacement (k : Type u) [CommRing k]
    (F : Prestack k) : FibrantReplacement F
