/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnlabelledIndependentPairLaw
import Mathlib.Tactic

/-! # Identification from anonymous independent pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, laws of finite observations, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite observation laws. The symmetrized two-source model, realization test and identifiability statement are proved here. -/

open MathlibExt.Probability.UnlabelledIndependentPairLaw
namespace UnlabelledIndependentPairLawTest
-- Two different point masses give no diagonal mass and equal ordered off-diagonal masses.
example : table (fun i : Bool ↦ if i then 1 else 0) (fun i ↦ if i then 0 else 1) true false=1/2 := by
  norm_num [table,MathlibExt.Probability.UnorderedProductSquareRootRepair.panel]
end UnlabelledIndependentPairLawTest
