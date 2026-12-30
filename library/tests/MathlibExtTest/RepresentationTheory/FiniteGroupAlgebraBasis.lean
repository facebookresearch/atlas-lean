/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.FiniteGroupAlgebraBasis

open MonoidAlgebra

variable (R G : Type*) [CommRing R] [Group G] [Finite G]

example (g : G) : (finiteGroupAlgebraBasis R G).1 g = single g (1 : R) := rfl

example (r s : R) (g h : G) :
    let e := (finiteGroupAlgebraBasis R G).1
    (r • e g) * (s • e h) = (r * s) • e (g * h) := by
  dsimp only
  obtain ⟨_, hbil, hmul⟩ := (finiteGroupAlgebraBasis R G).2
  rw [hbil.smul_left, hbil.smul_right, hmul, mul_smul]
