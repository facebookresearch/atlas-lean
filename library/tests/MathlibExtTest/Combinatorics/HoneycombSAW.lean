/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HoneycombConnectiveConstant

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombSAW Combinatorics.HoneycombBridge

namespace HoneycombSAWTest

private def hexagon : List HoneycombVertex :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨-1, 1, true⟩, ⟨-1, 1, false⟩, ⟨-1, 0, true⟩]

-- Entering the origin from below and leaving towards `(0, 0, true)` is a right turn.
example : turn below origin ⟨0, 0, true⟩ = -1 := by decide

-- Leaving towards `(-1, 0, true)` instead is a left turn.
example : turn below origin ⟨-1, 0, true⟩ = 1 := by decide

-- Going straight back, or to a non-neighbor, is not a turn.
example : turn below origin below = 0 := by decide

example : turn below origin ⟨5, 5, true⟩ = 0 := by decide

-- A hexagon traversed counterclockwise winds once, clockwise minus once.
example : cycleWinding hexagon = 6 := by decide

example : cycleWinding hexagon.reverse = -6 := by decide

-- An open walk: up from below, then right, right.
example : winding [below, origin, ⟨0, 0, true⟩, ⟨1, 0, false⟩] = -2 := by decide

-- The vertex-list count agrees with the direction-word count.
example : sawCount 3 = 12 := by
  rw [← walkCount_eq_sawCount]
  exact walkCount_three

example : 0 < sawCount 100 := sawCount_pos 100

example : criticalActivity⁻¹ = Real.sqrt (2 + Real.sqrt 2) := criticalActivity_inv

example : connectiveConstant = Real.sqrt (2 + Real.sqrt 2) := connectiveConstant_eq

end HoneycombSAWTest
