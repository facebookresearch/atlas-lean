/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OverlapBitEditMedian
import Mathlib.Tactic

/-! # Median repair of overlapping bit quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan describes sources uniform on finite supports. The closest existing bit labeling with two output quotas is determined here. -/

namespace OverlapBitEditMedianTest
open MathlibExt.InformationTheory.OverlapBitEditMedian

example : changes 7 3 5 2 0 ∧ changes 7 3 5 3 1 ∧ ¬ changes 7 3 5 0 2 := by
  norm_num [changes]

end OverlapBitEditMedianTest
