/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ExactVertexRanking.Components
meta import CSLibExt.Algorithms.Lean.Graph.ExactVertexRanking.Components

/-! Deleted vertices must not serve as transit vertices when computing a component. -/

namespace Cslib.Algorithms.Lean.ExactVertexRanking.ComponentsTests

open Finset SimpleGraph

private def G := fromRel (fun a b : Fin 5 => b.val = a.val + 1)
private instance : DecidableRel G.Adj := inferInstanceAs
  (DecidableRel (fromRel (fun a b : Fin 5 => b.val = a.val + 1)).Adj)
private def S : Finset (Fin 5) := {0,1,3,4}

example : Joined G (component G S 0) := (component_spec G S 0 (by decide)).2.2.1

private def check : IO Unit := do
  unless component G S 1 == {0,1} && component G S 3 == {3,4} do
    throw (IO.userError "the missing middle vertex separates both pairs")
  unless component G univ 4 == univ do throw (IO.userError "full path is connected")

#eval check

end Cslib.Algorithms.Lean.ExactVertexRanking.ComponentsTests
