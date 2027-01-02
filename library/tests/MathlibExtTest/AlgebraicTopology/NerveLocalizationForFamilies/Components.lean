/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.Components

open CategoryTheory SSet Opposite
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

-- Reflect zigzags between specified vertices, including in a disconnected simplicial set.
example {X Y : SSet} {f : X ⟶ Y} (h : WeakEquivalence f)
    {x y : X _⦋0⦌} (e : Y.Edge (f.app _ x) (f.app _ y)) :
    Relation.EqvGen π₀Rel x y :=
  (π₀.mk_eq_mk_iff x y).mp (h.bijective_mapπ₀.injective (π₀.sound e))
