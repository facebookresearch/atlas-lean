/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AlphabetScoreTableGauges
import Mathlib.Tactic

/-! # Reconstruction from all alphabet relabelling scores and both margins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, q-ary words and coordinate disagreements, pp. 132–134. Vadhan defines q-ary words and substitution distance. The information content of the whole family of relabelling scores is investigated here. -/

open MathlibExt.InformationTheory.AlphabetScoreTableGauges
namespace AlphabetScoreTableGaugesTest
-- Swapping both letters destroys all agreements in an identity table.
example : score (fun i j : Bool ↦ if i=j then 1 else 0) (Equiv.swap true false)=0 := by
  norm_num [score,Fintype.sum_bool]
end AlphabetScoreTableGaugesTest
