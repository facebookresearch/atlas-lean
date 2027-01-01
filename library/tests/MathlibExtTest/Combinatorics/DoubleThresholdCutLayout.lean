/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DoubleThresholdCutLayout
import Mathlib.Tactic

/-! # Interval layouts observed through two-threshold cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, random cuts, pp. 31–32. Vadhan counts expected crossings of a random cut. The two-threshold distribution and its anchored layout identification are proved here. -/

namespace DoubleThresholdCutLayoutTest
open MathlibExt.Combinatorics.DoubleThresholdCutLayout
example : rate (1/8) (3/4)=rate (7/8) (1/4) ∧ rate (1/8) (3/4)≠rate (1/8) (1/4) := by
  norm_num [rate,abs_of_nonneg,abs_of_nonpos]
end DoubleThresholdCutLayoutTest
