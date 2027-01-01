/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BoundedQuerySubsetInteractions
import Mathlib.Tactic

/-! # Interaction order of unbiased subset lookups

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. Vadhan bounds deterministic queries for worst-case accuracy of an oracle average. The exact unbiased representation with signed outputs is a different finite query model derived here. -/

open MathlibExt.Probability.BoundedQuerySubsetInteractions Finset
namespace BoundedQuerySubsetInteractionsTest
-- The conjunction of the two entries is zero on both singleton inputs but one when both
-- entries are present. All of its signal is a second-order interaction.
private def F (S : Finset Bool) : ℝ := if true ∈ S ∧ false ∈ S then 1 else 0
example : interaction F {true,false}=1 := by
  have rep : ∀ S : Finset Bool, (∑ T ∈ S.powerset, if T=univ then (1:ℝ) else 0)=F S := by
    intro S; rw [sum_ite_eq']; by_cases e : S=univ
    · subst S; simp [F]
    · have no : ¬(true ∈ S ∧ false ∈ S) := by intro h; apply e; ext b; cases b <;> simp [h]
      have bad : (univ : Finset Bool) ∉ S.powerset := fun h ↦ e (univ_subset_iff.mp (mem_powerset.mp h))
      simp only [bad,ite_false,F,no]
  rw [← (expand F).2 _ rep]; norm_num
end BoundedQuerySubsetInteractionsTest
