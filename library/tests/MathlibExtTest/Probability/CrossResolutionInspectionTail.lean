/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CrossResolutionInspectionTail
import Mathlib.Tactic

/-! # Renewal tail rigidity under asymmetric inspection rounding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan uses independence when analyzing sums of observations. The recurrence from rounded inspection data is local. -/

namespace CrossResolutionInspectionTailTest
open MathlibExt.Probability.CrossResolutionInspectionTail Finset

-- The earliest invisible signed perturbation in the width-two/three survey.
example (i j : ℕ) : cell 2 (fun n ↦ if n=0 then (-2:ℝ) else if n=1 then 1 else 0) i j=0 := by
  by_cases z : i=0 ∧ j=0
  · rcases z with ⟨rfl,rfl⟩; norm_num [cell,sum_range_succ]
  · have h : 2 ≤ i*2+j*3 := by omega
    dsimp only [cell]; apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
    have a : i*2+j*(2+1)+x+y≠0 := by omega
    have b : i*2+j*(2+1)+x+y≠1 := by omega
    simp only [a,b,ite_false]

end CrossResolutionInspectionTailTest
