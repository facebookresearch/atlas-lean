/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CrossBankLagReturnFloor
import Mathlib.Tactic

/-! # Calibrating two banks from tensor-return probabilities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3, independent walks on a tensor graph, p. 107. Vadhan describes independent component walks on tensor graphs. The two-lag masked return-table inverse is derived here. -/

namespace CrossBankLagReturnFloorTest
open MathlibExt.Probability.CrossBankLagReturnFloor

example : report (1/2) (1/3) 6 0 1=12 ∧ report (1/2) (1/3) 18 1 2=26 := by norm_num [report]

end CrossBankLagReturnFloorTest
