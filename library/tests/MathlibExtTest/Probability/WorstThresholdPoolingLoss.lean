/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WorstThresholdPoolingLoss
import Mathlib.Tactic

/-! # Threshold cost of posterior pooling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.4, Problem 6.7(1), p. 206; §6.1.1, Definition 6.2, p. 169. Vadhan asks how well a hidden value can be guessed from an observation. The cost-sensitive pooling regret and its maximum are proved here. -/

open MathlibExt.Probability.WorstThresholdPoolingLoss
namespace WorstThresholdPoolingLossTest
-- Pooling two equally weighted deterministic but opposite labels loses one half in total mass.
example : 2*cost (1/2) (1/2)-cost (1/2) 0-cost (1/2) 1=1/2 := by norm_num [cost]
end WorstThresholdPoolingLossTest
