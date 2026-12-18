/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OverlappingRivalErrorSwaps
import Mathlib.Tactic

/-! # Two rival thresholds under heterogeneous bit errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.3, list and unique decoding with random errors, p. 160. Vadhan asks about decoding over a random binary channel. The exchange of two error rates and its separate effects on the two list events are proved here. -/

namespace OverlappingRivalErrorSwapsTest
open MathlibExt.InformationTheory.OverlappingRivalErrorSwaps
example : risk (fun _ : Unit ↦ 1) (3/4) (1/4) (fun _ x y ↦ if x && !y then 1 else 0) =
    9/16 := by norm_num [risk]
end OverlappingRivalErrorSwapsTest
