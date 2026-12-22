/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.OpenBin
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.OpenBin

/-! Equal sizes stay separate IDs; zero items still open a bin from the empty state. -/

namespace Cslib.Algorithms.Lean.OfflinePacking.TestsOpenBin

private def check : IO Unit := do
  let w (_ : Nat) := 4
  unless put w 8 1 [[0]] == [[1,0]] && put w 7 1 [[0]] == [[1],[0]] do
    throw (IO.userError "insertion")
  unless put (fun _ : Nat => 0) 0 3 [] == [[3]] do throw (IO.userError "zero first item")
#eval check

end Cslib.Algorithms.Lean.OfflinePacking.TestsOpenBin
