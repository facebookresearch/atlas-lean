/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CongruentNumberPointCount

-- At the smallest admissible prime, the three affine points all have ordinate zero.
example : Nat.card (WeierstrassCurve.Affine.Point (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve (ZMod 3))) =
    4 := by
  simpa using WeierstrassCurve.Affine.natCard_point_congruentNumberCurve 3 1 (by decide) (by decide)
