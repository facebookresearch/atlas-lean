/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Topology.LightSolidification

open CategoryTheory
open MathlibExt.Topology.DerivedSolidCWHomologyWanted.LightCondensed
open MathlibExt.Topology.DerivedSolidCWHomologyWanted.LightCondensed.Solid

-- A map to a solid group factors uniquely through the solidification unit.
example (A : LightCondAb) (B : Solid) (f : A ⟶ isSolid.ι.obj B) :
    ∃! g : solidification.obj A ⟶ B,
      solidificationAdjunction.unit.app A ≫ isSolid.ι.map g = f := by
  exact (solidificationAdjunction.homEquiv A B).bijective.existsUnique f

-- Solidification fixes the solid objects.
example (B : Solid) : IsIso (solidificationAdjunction.counit.app B) := by infer_instance

example : solidification.Additive := inferInstance
