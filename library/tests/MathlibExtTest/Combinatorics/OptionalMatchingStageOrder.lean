/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OptionalMatchingStageOrder
import Mathlib.Tactic

/-! # Square obstructions to ordered optional pairings

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§2.2.3, Theorem 2.21, p. 22. Vadhan considers independent repetitions. The endpoint survey and exact
switching obstruction for two pairings are local. -/

namespace OptionalMatchingStageOrderTest
open MathlibExt.Combinatorics.OptionalMatchingStageOrder

example : let s : Fin 6 → Fin 6 := ![1,0,3,2,5,4]
    let t : Fin 6 → Fin 6 := ![5,2,1,4,3,0]
    panel s t 0 = {0,1,5,2} ∧ panel t s 0 ≠ panel s t 0 := by decide

end OptionalMatchingStageOrderTest
