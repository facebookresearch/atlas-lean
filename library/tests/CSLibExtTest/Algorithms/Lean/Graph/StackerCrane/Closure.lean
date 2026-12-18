/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Closure
meta import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Closure

/-! Directed reachability is asymmetric, and equal endpoints need no move. -/

namespace Cslib.Algorithms.Lean.StackerCrane.TestsClosure
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

private def check : IO Unit := do
  let M : Catalog := [(0,1,7),(1,2,2),(0,1,1),(2,2,0)]
  let D := closure M
  unless D[1]![0]! == some [] && D[0]![1] == none && D[3]![0]! == some [1] do
    throw (IO.userError "directed connector")
#eval check

end Cslib.Algorithms.Lean.StackerCrane.TestsClosure
