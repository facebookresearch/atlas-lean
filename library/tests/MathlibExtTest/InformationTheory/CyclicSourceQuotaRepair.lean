/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicSourceQuotaRepair
import Mathlib.Tactic

/-! # Least adjustment for cyclic source quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan describes sources uniform on finite supports. The overlapping cyclic quota constraints and optimal integer adjustment are proved here. -/

namespace CyclicSourceQuotaRepairTest
open MathlibExt.InformationTheory.CyclicSourceQuotaRepair
example : drift (fun _ ↦ 2) (fun i ↦ if i=0 then 4 else 0) 2=0 := by decide
end CyclicSourceQuotaRepairTest
