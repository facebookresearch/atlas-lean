/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicWindowAbstentionPeriod
import Mathlib.Tactic

/-! # Exact extraction on translated flat windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan examines flat sources and deterministic extraction. This translated-window classification and parity obstruction are derived here. -/

namespace CyclicWindowAbstentionPeriodTest
open MathlibExt.InformationTheory.CyclicWindowAbstentionPeriod
example : window (fun x : ℤ ↦ if x%2=0 then 1 else -1) 3 4=0 := by
  norm_num [window,Finset.sum_range_succ]
end CyclicWindowAbstentionPeriodTest
