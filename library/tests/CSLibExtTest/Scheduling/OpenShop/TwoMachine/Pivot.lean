/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.OpenShop.TwoMachine.Pivot
meta import CSLibExt.Scheduling.OpenShop.TwoMachine.Pivot

/-! Every type of critical bound occurs, including a single job strictly longer than either load. -/

namespace Cslib.Scheduling.TwoMachineOpenShop.TestsPivot

private def a (i : Fin 3) : ℕ := if i = 0 then 6 else 1
private def b (i : Fin 3) : ℕ := if i = 0 then 7 else 1
private def check : IO Unit := do
  let P := pivotPlan a b 0 13
  unless horizon a b == 13 && P.left 0 == 7 && P.right 0 == 0 do throw (IO.userError "pivot")
  unless P.left 1 == 0 && P.left 2 == 1 && P.right 1 == 11 && P.right 2 == 12 do
    throw (IO.userError "original order or alignment")
#eval check

end Cslib.Scheduling.TwoMachineOpenShop.TestsPivot
