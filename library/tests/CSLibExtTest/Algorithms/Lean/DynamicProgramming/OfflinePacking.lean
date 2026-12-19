/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking

/-! Fixed-order next-fit need not be optimal; empty and all-zero inputs differ. -/

namespace Cslib.Algorithms.Lean.OfflinePacking.TestsOfflinePacking

private def check : IO Unit := do
  unless (solve [6,6,4,4] 10).map Prod.fst == some 2 &&
      (solve [6,6,6] 10).map Prod.fst == some 3 do throw (IO.userError "wrong minimum")
  unless (solve [] 0).map Prod.fst == some 0 && (solve [0,0] 0).map Prod.fst == some 1 &&
      (solve [0,1] 0).isNone do throw (IO.userError "degenerate input")
#eval check

end Cslib.Algorithms.Lean.OfflinePacking.TestsOfflinePacking
