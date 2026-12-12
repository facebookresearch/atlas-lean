/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversedCheckpointPaymentBins
import Mathlib.Tactic

/-! # Payment traces from opposite checkpoint orders

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes transitions of a walk. The comparison of two ordered checkpoint payouts is derived here. -/

namespace ReversedCheckpointPaymentBinsTest
open MathlibExt.Probability.ReversedCheckpointPaymentBins

example (n : ℕ) (hn : n<4) : bin (1/2) (1/4) 3 2 n = bin (1/4) (1/2) 2 3 n := by
  have h := fibers (1/2) (1/4) 3 2 (1/4) (1/2) 2 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact (h.mpr (.inr (by norm_num)) n hn).1

end ReversedCheckpointPaymentBinsTest
