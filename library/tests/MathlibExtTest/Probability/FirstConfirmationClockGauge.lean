/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstConfirmationClockGauge
import Mathlib.Tactic

/-! # First confirmations under dependent repetitions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, p. 22. Vadhan analyzes repetition with independent outcomes. The correlated transition model and its stopping-bin ambiguity are derived here. -/

namespace FirstConfirmationClockGaugeTest
open MathlibExt.Probability.FirstConfirmationClockGauge
example (n : ℕ) : bin (1/2) (1/4) (1/4) n/bin (1/2) (1/4) (1/4) 0=
    bin (1/3) (1/2) (1/8) n/bin (1/3) (1/2) (1/8) 0 := by
  have h := classify (1/2) (1/4) (1/4) (1/3) (1/2) (1/8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (h.2.mp (by norm_num [bin]) n).1
end FirstConfirmationClockGaugeTest
