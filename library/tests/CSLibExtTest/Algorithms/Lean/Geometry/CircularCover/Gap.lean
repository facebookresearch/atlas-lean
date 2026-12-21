/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Gap
meta import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Gap
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation

/-! Two covered endpoints can enclose a completely uncovered open interval. -/

namespace Cslib.Algorithms.Lean.CircularCover.TestsGap

private def check : IO Unit := do
  let a : Fin 2 → Arc := ![.span 0 (2/5), .span (3/5) 0]
  unless gap a Finset.univ == some (2/5,3/5) && gap a ∅ == some (0,2/5) do
    throw (IO.userError "wrong uncovered cell")
#eval check

end Cslib.Algorithms.Lean.CircularCover.TestsGap
