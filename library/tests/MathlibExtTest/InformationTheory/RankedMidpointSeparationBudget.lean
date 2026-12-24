/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RankedMidpointSeparationBudget
import Mathlib.Tactic

/-! # Interior sign-crossing loss in midpoint threshold surveys

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336, §6.1.1, Definition 6.2
and Lemma 6.3, p. 169. Vadhan compares finite laws through event probabilities. The sign-crossing
penalty for a weighted ordered survey is local. -/

namespace RankedMidpointSeparationBudgetTest
open MathlibExt.InformationTheory.RankedMidpointSeparationBudget Finset

example : MathlibExt.InformationTheory.RankedMidpointSeparationBudget.midpoint
    ![(2:ℝ),-3,1] (1 : Fin 3) = 1 := by
  norm_num [MathlibExt.InformationTheory.RankedMidpointSeparationBudget.midpoint,Fin.sum_univ_succ]

end RankedMidpointSeparationBudgetTest
