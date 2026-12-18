/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Layers
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Layers

/-! The row count is binomial, and the full row retains the lighter possible open bin. -/

namespace Cslib.Algorithms.Lean.OfflinePacking.TestsLayers

private def check : IO Unit := do
  let w : Fin 3 → Nat := fun i => [6,4,3][i.val]!
  let U : Finset (Fin 3) := Finset.univ
  let some bs := (layer w 10 U 3).lookup U | throw (IO.userError "missing subset")
  unless bs.length == 2 && active w bs == 3 && (keys U 2).length == 3 do
    throw (IO.userError "open load or subset keys")
  -- The empty predecessor is optimal, but a raw singleton update still places an oversized ID.
  let tooBig : Fin 1 → ℕ := fun _ => 3
  let bad := update tooBig 2 (fun _ => []) ({0} : Finset (Fin 1))
  unless bad == [[0]] && active tooBig bad == 3 do throw (IO.userError "unexpected raw update")
#eval check

end Cslib.Algorithms.Lean.OfflinePacking.TestsLayers
