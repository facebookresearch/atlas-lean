/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Knapsack
meta import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Knapsack

/-! Equal-cost branch choices compete by reward; the too-expensive cost is absent. -/

namespace Cslib.Algorithms.Lean.TreeOrienteering.TestsKnapsack

private abbrev T : Tree := ((Tree.tip 0).graft 2 (.tip 1)).graft 2 (.tip 2)
-- A valid closed walk uses a unit edge four times. The table only needs costs 0 and 2:
-- the cheaper return already collects both vertices' prizes.
private abbrev edge := (Tree.tip 0).graft 1 (.tip 1)
example : edge.Route 0 [1,0,1,0] 0 4 := by
  have go : edge.Step 0 1 1 := by simp [Tree.Step,Tree.root]
  have back : edge.Step 1 1 0 := by simp [Tree.Step,Tree.root]
  exact Tree.Route.move go (.move back (.move go (.move back (.stay 0))))

private def check : IO Unit := do
  unless ((table (fun _ => 1) 0 4 edge).map Trip.cost).mergeSort == [0,2] do
    throw (IO.userError "the table need not enumerate repeated detours")
  let rs := table id 0 4 T
  unless (rs.map Trip.cost).mergeSort == [0,4] do throw (IO.userError "duplicate or missing row")
  unless (rs.find? (·.cost == 4)).map Trip.gain == some 2 do throw (IO.userError "lost prize")
  -- With a repeated label a row need not be realized: the only vertex counts twice.
  unless (table (fun _ => 1) 0 0 ((Tree.tip 0).graft 0 (.tip 0))).map Trip.gain == [2] do
    throw (IO.userError "a repeated label is counted in both parts")
#eval check

end Cslib.Algorithms.Lean.TreeOrienteering.TestsKnapsack
