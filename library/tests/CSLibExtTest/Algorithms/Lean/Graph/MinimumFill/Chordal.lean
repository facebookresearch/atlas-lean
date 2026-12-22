/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Chordal
meta import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Chordal

/-! Already chordal and empty inputs have no paid fill edge. -/

namespace Cslib.Algorithms.Lean.MinimumFill.TestsChordal

private def check : IO Unit := do
  unless (solve (0,[],0)).1==0 && (solve (4,[(3,2),(1,0),(1,2)],0)).1==0 do
    throw (IO.userError "nonzero chordal optimum")
#eval check

end Cslib.Algorithms.Lean.MinimumFill.TestsChordal
