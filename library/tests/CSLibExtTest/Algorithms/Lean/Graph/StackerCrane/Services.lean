/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Services
meta import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Services

/-! A connector can use a required ID again while leaving real moves in the certificate. -/

namespace Cslib.Algorithms.Lean.StackerCrane.TestsServices
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

private def check : IO Unit := do
  let M : Catalog := [(0,1,3),(1,2,1),(2,0,1)]
  let D := closure M; let conn (a b : Id M) := D[b.val][a.val]
  let a : Fin 3 := 0; let j : Fin 3 := 2
  let next := advance M conn (fun _ e => conn e a) {j} a
  unless next == some [1,2] do throw (IO.userError "expanded service segment")
#eval check

end Cslib.Algorithms.Lean.StackerCrane.TestsServices
