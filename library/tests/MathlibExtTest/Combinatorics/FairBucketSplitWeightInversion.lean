/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FairBucketSplitWeightInversion
import Mathlib.Tactic

/-! # Identifying weights from a random bucket split

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary hashing, pp. 66–67. Vadhan treats hash functions and dictionary collisions. The fair secondary split of a weighted bucket and the inverse theorem are proved here. -/

open MathlibExt.Combinatorics.FairBucketSplitWeightInversion
namespace FairBucketSplitWeightInversionTest
-- Two unit keys can produce child load one, but one key of weight two never can.
example : atom [1,1] 1=1/2 ∧ atom [2] 1=0 := by norm_num [atom]
end FairBucketSplitWeightInversionTest
