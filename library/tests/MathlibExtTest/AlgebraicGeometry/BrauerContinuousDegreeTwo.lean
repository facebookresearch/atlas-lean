/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BrauerContinuousDegreeTwo

open Field AlgebraicGeometry.BrauerCoefficients

variable {K : Type} [Field K]

example (a : Br K) : ∃ c : TwoCocycles K, cocycleClass K c = a :=
  cocycleClass_surjective K a

example (c : TwoCocycles K) (g h : absoluteGaloisGroup K) :
    triple c 1 g (g * h) = inhomogeneousValue K c g h := rfl

example (c : TwoCocycles K)
    (b : (unitsRep K).homogeneousCochains.X 1)
    (h : ∀ x y z, triple c x y z = b.val y z - b.val x z + b.val x y) :
    cocycleClass K c = 0 := by
  rw [← cocycleClass_zero K, cocycleClass_eq_iff]
  refine ⟨b, fun x y z => ?_⟩
  rw [h, show triple (0 : TwoCocycles K) x y z = 0 by unfold triple; rw [map_zero]; rfl]
  exact sub_zero _
