/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.RealizedCylinderExtension

open CategoryTheory MonoidalCategory SSet.IntervalCylinder
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

universe u

-- One can attach both ends in a second independent direction.
example {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (hi : WeakEquivalence i) :
    WeakEquivalence (corner (corner i).ι).ι := by
  have : Mono (Arrow.mk edge.{u}).hom := instMonoEdge
  have : Mono (Arrow.mk i).hom := ‹Mono i›
  have : Mono (corner i).ι := inferInstanceAs (Mono (Arrow.mk edge □ Arrow.mk i).hom)
  exact weakEquivalence_corner _ (weakEquivalence_corner i hi)
