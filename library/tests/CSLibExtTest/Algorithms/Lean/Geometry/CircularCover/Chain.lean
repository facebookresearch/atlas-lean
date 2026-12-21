/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Chain
meta import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Chain
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Repeated goals are shared; absent goals have no table. -/

namespace Cslib.Algorithms.Lean.CircularCover.TestsChain

private def check : IO Unit := do
  let a : Fin 3 → Arc := ![.span 0 (1/4), .span (1/4) (3/4), .span 0 (3/4)]
  let w : Fin 3 → ℚ≥0 := ![1/2,1/3,2]
  let b := bank a w [3/4,3/4,1]
  unless b.length == 2 && fromBank a w b 0 (3/4) == some {0,1} &&
      (fromBank a w b 0 (1/8)).isNone do throw (IO.userError "shared suffix query")
#eval check

-- There is no grid point between 1/4 and 1/2 in this catalog. The grid predicate
-- accepts the empty purchase, but the optimizer has no ordinary arc at this off-grid start.
private def onlyWhole (_ : Fin 1) : Arc := .whole
example : Across onlyWhole (1/4) (1/2) ∅ := by
  intro p hp lo hi
  have ends : p = 0 ∨ p = 1 := by
    simpa [grid, onlyWhole, Arc.start, Arc.stop] using hp
  rcases ends with rfl | rfl <;> norm_num at *
private def checkOffGrid : IO Unit := do
  unless (line onlyWhole (fun _ => 0) (1/4) (1/2)).isNone do
    throw (IO.userError "unexpected ordinary cover off the grid")
#eval checkOffGrid

end Cslib.Algorithms.Lean.CircularCover.TestsChain
