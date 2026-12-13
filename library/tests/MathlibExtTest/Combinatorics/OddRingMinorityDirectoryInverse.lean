/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OddRingMinorityDirectoryInverse
import Mathlib.Tactic

/-! # Odd-ring minority directory calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan describes static collisions. The edge-by-edge triple occupancy experiment, odd-cycle existence and uniqueness, and even-cycle obstruction are derived here. -/

namespace OddRingMinorityDirectoryInverseTest
open MathlibExt.Combinatorics.OddRingMinorityDirectoryInverse

example : edge (1/6) (1/3)=1/36 ∧ edge (1/4) (1/4)=1/32 := by norm_num [edge]

end OddRingMinorityDirectoryInverseTest
