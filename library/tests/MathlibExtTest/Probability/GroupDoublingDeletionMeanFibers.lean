/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GroupDoublingDeletionMeanFibers
import Mathlib.Tactic

/-! # Means after individual group deletion and duplication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates estimation of an oracle average. The joint mean-and-group inverse from two reweightings is proved here. -/

namespace GroupDoublingDeletionMeanFibersTest
open MathlibExt.Probability.GroupDoublingDeletionMeanFibers

example : means (1/4) (1/4) (1/2) = (1/3,3/5) := by norm_num [means]

end GroupDoublingDeletionMeanFibersTest
