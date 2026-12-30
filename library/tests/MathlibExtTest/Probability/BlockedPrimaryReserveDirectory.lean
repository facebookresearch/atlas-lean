/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlockedPrimaryReserveDirectory
import Mathlib.Tactic

/-! # Replacement through an unknown reserve directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, address lookup, p. 67. Vadhan uses hash-address lookup. The rerouting experiment with unknown primary and reserve laws is defined here. -/

namespace BlockedPrimaryReserveDirectoryTest
open MathlibExt.Probability.BlockedPrimaryReserveDirectory

example : share (fun i : Bool ↦ if i then 1/3 else 2/3) (fun _ ↦ 1/2) true false=1 := by
  norm_num [share]

end BlockedPrimaryReserveDirectoryTest
