/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshRelaxationBudgetExponent
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

open Real

example {I : Type*} [Fintype I] (S : Finset I) (hS : S.Nonempty) :
    ∃ a : I → ℝ, ((∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1) ∧ (∑ i ∈ S, a i) = 1 := by
  classical
  obtain ⟨a, ha, g, _, top, _⟩ := walsh_relaxation_budget_exponent {S} (singleton_nonempty S)
    (by simpa using hS) (fun _ => 1) (by simp)
  refine ⟨a, ha, le_antisymm ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
    ha.1 i)).trans_eq ha.2) ?_⟩
  obtain ⟨j, hj⟩ := hS
  have bd := top (fun i => if i = j then 1 else 0) ⟨fun i => by dsimp only; split_ifs <;> norm_num, by simp⟩
  simpa [hj] using bd
