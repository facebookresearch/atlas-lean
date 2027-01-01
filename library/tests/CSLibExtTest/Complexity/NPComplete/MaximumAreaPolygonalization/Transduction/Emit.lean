/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Transduction.Emit

/-!
# Rendering normalized and rectangular inputs
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction

example (t : Table) : render t (Cells.normalize []) = emit t 1 1 [true, false] := by
  rw [show Cells.normalize [] = Cells.encode 1 1 [true, false] from rfl, render_encode]

example (t : Table) (b : List Bool) :
    render t (true :: true :: false :: true :: false :: b) = emit t 1 2 b :=
  render_encode t 1 2 b

example (t : Table) : Cslib.Complexity.IsPolyTime (render t) := renderTime t

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction
