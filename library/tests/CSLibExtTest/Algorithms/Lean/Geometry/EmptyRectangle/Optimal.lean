/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Optimal
meta import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Optimal

/-! Four rectangles tie across three vertical strips, including two gaps in the full-width
strip. Flat boxes have no positive maximizers. -/

namespace AxisRectangle.TestsOptimal
open AxisRectangle
open Cslib.Algorithms.Lean.EmptyRectangle

private def check : IO Unit := do
  let B : Frame ℚ := ((0,2),(0,2)); let P : Finset (ℚ × ℚ) := {(1,1)}
  let ws : Finset (Frame ℚ) := {((0,1),(0,2)),((1,2),(0,2)),((0,2),(0,1)),((0,2),(1,2))}
  unless maximizers B P == ws && maximizers ((0,0),(0,2)) P == ∅ do
    throw (IO.userError "tied or flat optima")
#eval check

end AxisRectangle.TestsOptimal
