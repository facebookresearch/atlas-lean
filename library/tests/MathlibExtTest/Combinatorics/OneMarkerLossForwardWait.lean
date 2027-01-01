/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OneMarkerLossForwardWait
import Mathlib.Tactic

/-! # Adversarial erasure in a forward seed patrol

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2, one-sided random trials, p. 19. Vadhan discusses one-sided randomized tests. The circular patrol gap design with a missing success marker is derived here. -/

namespace OneMarkerLossForwardWaitTest
open MathlibExt.Combinatorics.OneMarkerLossForwardWait

example : bill (fun _ : Bool ↦ 2) (fun j ↦ if j then 3 else 2) false true=33 := by
  norm_num [bill,Fintype.sum_bool]

end OneMarkerLossForwardWaitTest
