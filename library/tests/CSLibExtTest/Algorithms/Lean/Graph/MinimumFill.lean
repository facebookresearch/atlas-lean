/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MinimumFill
meta import CSLibExt.Algorithms.Lean.Graph.MinimumFill

/-! Minimum and merely inclusion-minimal fill can differ on the same graph. -/

namespace Cslib.Algorithms.Lean.MinimumFill.TestsMinimumFill

private def check : IO Unit := do
  let i : MetaMathlibExt.Complexity.NPComplete.MinimumFillIn.MinimumFillInInstance :=
    (5,[(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)],1)
  let (k,_,es) := solve i
  unless k==1 && es==[(0,1)] && (forced (input i) [0,1,2,3,4]).card==3 do
    throw (IO.userError "minimized inclusion instead of number of added edges")
#eval check

end Cslib.Algorithms.Lean.MinimumFill.TestsMinimumFill
