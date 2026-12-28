/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BinaryBucketSplitFluctuation
import Mathlib.Tactic

/-! # Pair separation under a fair bucket split

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static hashing, pp. 66–67. Vadhan defines pairwise independent hashing and discusses collisions. The split-gain moments for fresh independent address bits are proved here. -/

open MathlibExt.Combinatorics.BinaryBucketSplitFluctuation
namespace BinaryBucketSplitFluctuationTest
-- Two fair resident bits separate a single existing pair half the time.
example : avg 2 (separated 2) 0=1/2 := by norm_num [avg,separated]
end BinaryBucketSplitFluctuationTest
