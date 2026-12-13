/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes

/-! Identical columns retain distinct original IDs even on a matrix with no rows. -/

namespace Cslib.Algorithms.Lean.ConsecutiveOnes.TestsConsecutiveOnes

private def check : IO Unit := do
  let A : Fin 0 → Fin 4 → Bool := fun i => Fin.elim0 i
  unless (solve A).1 == 24 && (solve A).2.isSome do throw (IO.userError "lost column identities")
#eval check

end Cslib.Algorithms.Lean.ConsecutiveOnes.TestsConsecutiveOnes
