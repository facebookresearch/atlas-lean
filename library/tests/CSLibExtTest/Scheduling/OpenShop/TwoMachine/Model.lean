/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.OpenShop.TwoMachine.Model

/-! A zero-length interval occupies no machine time, even inside another operation. -/

namespace Cslib.Scheduling.TwoMachineOpenShop.TestsModel

example : Apart 3 0 0 7 := Or.inl rfl
example : ¬ Apart 2 2 1 3 := by unfold Apart; decide
example : horizon (fun i : Fin 0 => i.elim0) (fun i => i.elim0) = 0 := by decide

end Cslib.Scheduling.TwoMachineOpenShop.TestsModel
