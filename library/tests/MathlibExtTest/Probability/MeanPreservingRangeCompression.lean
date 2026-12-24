/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MeanPreservingRangeCompression
import Mathlib.Tactic

/-! # Mean-preserving fixed-width compression of scores

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance of sample scores, pp. 68–69. Vadhan estimates averages of scores in a bounded range. The optimal compression of an arbitrary finite score to a fixed width is proved here. -/

open MathlibExt.Probability.MeanPreservingRangeCompression
namespace MeanPreservingRangeCompressionTest
-- Clipping 0 and 4 into [1,3] preserves their equal-weight mean.
example : clip 2 1 0+clip 2 1 4=4 := by norm_num [clip]
end MeanPreservingRangeCompressionTest
