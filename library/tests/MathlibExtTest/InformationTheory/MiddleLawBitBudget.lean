/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MiddleLawBitBudget
import Mathlib.Tactic

/-! # Endpoint separation with a constrained middle-source reading

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336, §6.1.1, Definition 6.2
and Lemma 6.3, p. 169. Vadhan defines statistical difference by event probabilities. The sharp
separation formula with an additional midpoint constraint is local. -/

namespace MiddleLawBitBudgetTest
open MathlibExt.InformationTheory.MiddleLawBitBudget Finset

example : let a : Fin 3 → ℝ := ![1,-1,0]; let b : Fin 3 → ℝ := ![-1,-1,2]
    (∑ i, |a i-(1/2:ℝ)*b i|) + (1/4:ℝ)*|1/2| = 25/8 := by
  norm_num [Fin.sum_univ_succ]

end MiddleLawBitBudgetTest
