/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.BallFinal

/-!
# The squared norm and the automorphisms of the ball

The form `d dᶜ` of the squared norm, and the points which an automorphism of the unit ball
exchanges.
-/

namespace MathlibExtTest.AlgebraicGeometry.NefPositiveVolume.Internal.BallFinal

open MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
open MathlibExt.AlgebraicGeometry
open KahlerClassGeometry

variable {n : ℕ}

-- The form `d dᶜ` of the squared norm is four times the standard form.
example (z : Coordinates n) :
    ddcEuclid (fun y : Coordinates n ↦ ‖y‖ ^ 2) z = (4 : ℝ) • stdForm n := by
  simpa using ddcEuclid_normSq 1 0 z

-- The automorphism of the ball exchanges the centre and its parameter.
example {a : Coordinates n} (ha : ‖a‖ < 1) : moebius a (moebius a 0) = 0 := by
  rw [moebius_zero, moebius_self ha]

end MathlibExtTest.AlgebraicGeometry.NefPositiveVolume.Internal.BallFinal
