/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrefixHashIsolationDepth
import Mathlib.Tactic

/-! # Isolation depth of prefix hash addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan uses pairwise collision bounds for static perfect hashing. Here independent full addresses are supplied, and the prefix isolation tail and truncated depth are calculated exactly. -/

open MathlibExt.Probability.PrefixHashIsolationDepth InformationTheory.FixedMarginalGuessing Finset
namespace PrefixHashIsolationDepthTest
-- Even at the full one-bit address level, two competitors both miss a specified fair
-- target with probability one quarter. Isolation is not guaranteed by reaching the cap.
example (a : Bool) : (1-bucket id (fun _ : Bool ↦ (1:ℝ)/2) (id a))^2=1/4 := by
  unfold bucket; rw [Fintype.sum_bool]; cases a <;> norm_num
end PrefixHashIsolationDepthTest
