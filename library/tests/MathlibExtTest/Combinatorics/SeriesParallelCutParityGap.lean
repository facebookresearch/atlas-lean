/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SeriesParallelCutParityGap
import Mathlib.Tactic

/-! # Terminal parity gaps of series-parallel cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32. Vadhan defines MaxCut and gives an unrestricted randomized approximation. These exact two-terminal recursions use series-parallel composition and arbitrary real edge weights. -/

open MathlibExt.Combinatorics.SeriesParallelCutParityGap
namespace SeriesParallelCutParityGapTest
-- A path with edge weights three and five prefers equal outer terminals. Adding a direct
-- edge of weight four in parallel reverses that preference and leaves a gap of one.
private def net : Net := .parallel (.series (.edge 3) (.edge 5)) (.edge 4)
example : best net true=9 ∧ best net false=8 := by norm_num [net,best]
end SeriesParallelCutParityGapTest
