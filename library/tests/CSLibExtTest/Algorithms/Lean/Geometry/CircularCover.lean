/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.CircularCover
meta import CSLibExt.Algorithms.Lean.Geometry.CircularCover
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation

/-! Neither seam arc alone suffices; their two extreme pieces come from different IDs. -/

namespace Cslib.Algorithms.Lean.CircularCover.TestsSolve

private def check : IO Unit := do
  let a : Fin 3 → Arc := ![.span (4/5) (2/5), .span (3/5) (1/5), .span (2/5) (3/5)]
  let w : Fin 3 → ℚ≥0 := ![1,2,3]
  unless solve a w == some (6,Finset.univ) do throw (IO.userError "missed two distinct seam IDs")
  let b : Fin 2 → Arc := ![.span (3/4) (2/3), .span (1/2) (1/4)]
  unless solve b (fun _ => 1) == some (2,Finset.univ) do throw (IO.userError "overlapping seam pieces")
#eval check

end Cslib.Algorithms.Lean.CircularCover.TestsSolve
