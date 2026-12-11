/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LeastLoadChoiceHistogram
import Mathlib.Tactic

/-! # Load-level transitions with multiple bucket choices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan uses one hash address in the static dictionary. The alternative-choice experiment and exact finite occupancy transition law here use independent candidate addresses. -/

open MathlibExt.Probability.LeastLoadChoiceHistogram Finset
namespace LeastLoadChoiceHistogramTest
-- Two fair candidates both see the occupied bucket with probability one quarter.
-- Otherwise the empty bucket wins and the count of nonempty buckets rises by one.
private def L (b : Bool) : ℕ := if b then 1 else 0
example : (tail (fun _ : Bool ↦ (1:ℝ)/2) L 0)^2-(tail (fun _ : Bool ↦ (1:ℝ)/2) L 1)^2=3/4 := by
  unfold tail; simp_rw [sum_filter,Fintype.sum_bool]; norm_num [L]
end LeastLoadChoiceHistogramTest
