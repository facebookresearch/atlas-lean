/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Wheel

/-! # Tests for the signal spokes and the last gap -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

example (m : Shape) (x : m.Slot) (b : Bool) : Wire (m.spoke x b).points :=
  Route.wire (m.spoke_check x b).1

-- The last gap connects back to the first pair, even on a unary tile.
example : (Shape.n.spoke (0, 0) true).first.Tight (Shape.n.spoke (0, 4) false).first :=
  Route.initial (Shape.n.spoke_cross (0, 0) (0, 4) true false (by decide))

example : (Shape.wne.spoke (2, 0) true).first.Tight
    (Shape.wne.spoke (0, 4) false).first :=
  Route.initial (Shape.wne.spoke_cross (2, 0) (0, 4) true false (by decide))

-- In each arm the main wheel advances from slot 3 to 2 to 1, then changes arm.
example : Shape.we.neighbors (0, 3) (0, 2) true false := by decide
example : Shape.we.neighbors (0, 1) (1, 3) true false := by decide
example : Shape.we.neighbors (0, 1) (1, 3) false true = false := by decide

example : (Shape.wn.spoke (1, 2) true).last.pos = (3, -450) := by decide
