/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.OpenShop.TwoMachine.Timetable
meta import CSLibExt.Scheduling.OpenShop.TwoMachine.Timetable

/-! Exercise the materialized scan and the exchange of machines, including empty and tied work. -/

namespace Cslib.Scheduling.TwoMachineOpenShop.TestsTimetable

private def check : IO Unit := do
  unless (timetable (fun i : Fin 0 => i.elim0) (fun i => i.elim0)).isEmpty do
    throw (IO.userError "empty batch")
  let a (i : Fin 3) := if i = 2 then 7 else 1
  let b (i : Fin 3) := if i = 2 then 6 else 1
  let q := (timetable a b).map (fun (i,x,y) => (i.val,x,y))
  unless q == [(2,0,7),(0,11,0),(1,12,1)] do throw (IO.userError "swapped machine labels")
#eval check

end Cslib.Scheduling.TwoMachineOpenShop.TestsTimetable
