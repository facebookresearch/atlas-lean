/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Seam
meta import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Seam
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation

/-! One arc acting twice as a seam witness still has one original ID. -/

namespace Cslib.Algorithms.Lean.CircularCover.TestsSeam

private def check : IO Unit := do
  let a : Fin 2 → Arc := ![.span (2/3) (1/3), .span (1/3) (2/3)]
  let seeds := anchors a
  unless seeds == [(∅,0,1),({0},1/3,2/3)] do throw (IO.userError "single seam anchor")
#eval check

end Cslib.Algorithms.Lean.CircularCover.TestsSeam
