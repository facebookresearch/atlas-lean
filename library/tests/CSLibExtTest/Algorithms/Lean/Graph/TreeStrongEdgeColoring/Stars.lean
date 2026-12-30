/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeStrongEdgeColoring.Stars
meta import CSLibExt.Algorithms.Lean.Graph.TreeStrongEdgeColoring.Stars

/-! Extension from a parent star with a nonconsecutive choice of colors. -/

namespace Cslib.Algorithms.Lean.TreeStrongEdgeColoring.StarsTests

open SimpleGraph

private abbrev G := fromRel fun u v : Fin 6 =>
  (u,v) ∈ ([(0,1),(0,2),(0,3),(1,4),(1,5)] : List (Fin 6 × Fin 6))
private def parent (x : Fin 6) := if x = 1 then 4 else if x = 2 then 1 else 3

example (h : RowOK G 0 parent) : Compatible G 0 1 parent (childRow G 0 1 parent) :=
  (childRow_ok G (by decide) h).2

private def check : IO Unit := do
  let child := childRow G 0 1 parent
  unless starBound G == 5 && child 0 == 4 && child 4 == 0 && child 5 == 2 do
    throw (IO.userError "copy the common edge and use only the complement {0,2}")

#eval check

end Cslib.Algorithms.Lean.TreeStrongEdgeColoring.StarsTests
