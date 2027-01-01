/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversedWitnessGapScan
import Mathlib.Tactic

/-! # Two successive gaps in a reversed witness scan

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, first satisfied clause, p. 30. Vadhan counts a satisfying assignment at its first satisfied clause. The randomized circular scan and its directional gap-inventory calibration are derived here. -/

namespace ReversedWitnessGapScanTest
open MathlibExt.Probability.ReversedWitnessGapScan

example : readout 2 (fun i j ↦ if i=0 ∧ j=1 then 3 else 0) (1/3) 0 1=2 := by
  norm_num [readout,Finset.sum_range_succ]

end ReversedWitnessGapScanTest
