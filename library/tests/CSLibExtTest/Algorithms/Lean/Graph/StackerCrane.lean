/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.StackerCrane
meta import CSLibExt.Algorithms.Lean.Graph.StackerCrane

/-! Travel edges in both orientations remain optional and distinct from service moves. -/

namespace Cslib.Algorithms.Lean.StackerCrane.TestsStackerCrane
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

private def check : IO Unit := do
  let i : StackerCraneInstance := (2,[(0,1,5)],[(0,1,2)],7)
  unless (solve i).map (fun (v,c) => (v,c.map Fin.val)) == some (7,[0,2]) do
    throw (IO.userError "reverse direction or service label")
  unless (solve (0,[],[],0)).map Prod.fst == some 0 do throw (IO.userError "empty tour")
#eval check

end Cslib.Algorithms.Lean.StackerCrane.TestsStackerCrane
