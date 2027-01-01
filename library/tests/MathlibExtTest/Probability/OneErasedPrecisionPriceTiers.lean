/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneErasedPrecisionPriceTiers
import Mathlib.Tactic

/-! # Price tiers for precision surviving one erased batch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an accurate estimate of an oracle mean. The batch purchases and single adverse erasure are a separate design problem. -/

namespace OneErasedPrecisionPriceTiersTest
open MathlibExt.Probability.OneErasedPrecisionPriceTiers Finset

example : survives (fun i : Bool ↦ if i then 3 else 1)=1 := by
  have e : univ.sup' univ_nonempty (fun i : Bool ↦ if i then (3:ℝ) else 1)=3 := by
    apply le_antisymm (sup'_le _ _ (by intro i _; cases i <;> norm_num))
    exact le_sup' (fun i : Bool ↦ if i then (3:ℝ) else 1) (mem_univ true)
  norm_num [survives,e,Fintype.sum_bool]

end OneErasedPrecisionPriceTiersTest
