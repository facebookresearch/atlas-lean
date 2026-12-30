/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Gate

/-! # Tests for connections inside constraint tiles -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

example (m : Shape) (i : m.Slot) : Wire (m.bridge i).points :=
  Route.wire (m.bridge_check i)

example (m : Shape) (i j : m.Slot) (h : i ≠ j) :
    (m.bridge i).first.Far (m.bridge j).first :=
  Route.initial (m.bridge_cross i j h)

-- A unary gate has separate pairs on its two sides.
example : (Shape.n.bridge (0, 1)).last = Shape.n.port 0 0 := by decide
example : (Shape.n.bridge (0, 4)).last = Shape.n.port 0 6 := by decide

-- The center connection wraps from east to west.
example : (Shape.wne.bridge (2, 2)).first.pos = (450, 3) := by decide
example : (Shape.wne.bridge (2, 2)).last.pos = (-450, 3) := by decide

-- Crossing connections would be rejected even with four different endpoints.
private def across : Route := Route.via ⟨(-450, 0), 1⟩ [] ⟨(450, 0), 1⟩
private def down : Route := Route.via ⟨(0, -450), 1⟩ [] ⟨(0, 450), 1⟩

example : across.check && down.check := by decide
example : across.cross down false = false := by decide
