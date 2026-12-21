/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.Layers
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.Layers

/-! Each prefix subset gets a state; elapsed waiting for still-uncovered elements is not free. -/

namespace Cslib.Algorithms.Lean.MinSumSetCover.TestsLayers

private def F : ℕ → Finset ℕ | 8 => {0} | 6 => {1} | _ => {0,1}
private def check : IO Unit := do
  let r := layer F {0,1} (fun x => x+1) (fun _ => 1) [8,6,3] 2
  let some z := r.find? (·.used == {8,6}) | throw (IO.userError "missing original subset")
  unless r.length == 3 && z.cost == 4 && z.order == [6,8] && z.waiting == 0 do
    throw (IO.userError "wrong prefix optimum")
#eval check

end Cslib.Algorithms.Lean.MinSumSetCover.TestsLayers
