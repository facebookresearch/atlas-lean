/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Residual
meta import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Residual

/-! A path through eliminated vertices gives an edge between remaining endpoints. -/

namespace Cslib.Algorithms.Lean.MinimumFill.TestsResidual

private def check : IO Unit := do
  let E : Edges 4 := {(0,1),(1,2),(2,3)}
  unless (0,3) ∈ matrix E [1,2] && matrix E [1,2] == matrix E [2,1] &&
      (0,3) ∉ matrix E [1] do throw (IO.userError "restricted intermediates")
#eval check

end Cslib.Algorithms.Lean.MinimumFill.TestsResidual
