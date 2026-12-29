/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CorruptPartialOracleRange
import Mathlib.Tactic

/-! # Certified score range from corrupt partial reads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan asks to approximate a bounded oracle average. The partial-report corruption model, extremal totals and minimax radius are proved here. -/

open MathlibExt.Probability.CorruptPartialOracleRange
namespace CorruptPartialOracleRangeTest
-- A zero report and a true value of one on the sole read use one replacement.
example : fits (Finset.univ : Finset Unit) (fun _ ↦ 0) 1 (fun _ ↦ 1) := by
  norm_num [fits]
end CorruptPartialOracleRangeTest
