/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Table
meta import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Table

/-! A cardinality layer retains one attaining order for each subset. -/

namespace Cslib.Algorithms.Lean.MinimumFill.TestsTable

private def check : IO Unit := do
  let E : Edges 4 := ∅
  let rows := layer E 2
  let some (k,l) := rows.lookup {1,3} | throw (IO.userError "missing survivor set")
  unless rows.length == 6 && k == 0 && l.toFinset == {1,3} do throw (IO.userError "wrong row")
#eval check

end Cslib.Algorithms.Lean.MinimumFill.TestsTable
