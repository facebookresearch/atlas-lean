/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MajorityUnanimityJointTicketRegion
import Mathlib.Tactic

/-! # Coupled majority and unanimity counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, majority error reduction, pp. 22–23. Vadhan reduces error using independent repetitions. The exact joint majority–unanimity region for arbitrary couplings on a finite ticket pool is derived here. -/

namespace MajorityUnanimityJointTicketRegionTest
open MathlibExt.Probability.MajorityUnanimityJointTicketRegion
example : realizes 10 4 4 4 4 1 := by
  exact (region 10 4 4 4 4 1).1.mpr (by decide)
end MajorityUnanimityJointTicketRegionTest
