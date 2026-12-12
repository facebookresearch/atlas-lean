/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.NutrientHarvestBudget
import Mathlib.Tactic.NormNum

/-! # Nutrient stock and prefix-budget regression checks -/

namespace DomainsTest.EarthScience

open _root_.EarthScience

-- At the empty horizon there is only the initial stock and neither sum has any terms.
example {N input loss harvest : ℕ → ℝ} (h₀ : 0 ≤ N 0) :
    (∀ j ≤ (0 : ℕ), 0 ≤ N j) ∧
      (∀ j ≤ (0 : ℕ), (∑ k ∈ Finset.range j, (loss k + harvest k)) ≤
        N 0 + ∑ k ∈ Finset.range j, input k) := by
  constructor <;> intro j hj <;> obtain rfl := Nat.eq_zero_of_le_zero hj <;> simpa using h₀

-- With zero input, positive harvest export strictly decreases stock even if other loss is zero.
example {before after loss harvest : ℝ} (hloss : 0 ≤ loss) (hharvest : 0 < harvest)
    (hstep : after = before + 0 - loss - harvest) : after < before := by
  rw [hstep, add_zero]
  exact (sub_lt_self _ hharvest).trans_le (sub_le_self _ hloss)

-- The page's example: export 2 with no replenishment or other losses takes stock from 10 to 8.
-- Compute the prefix budgets independently and use them to certify this path via the public iff.
example :
    let N : ℕ → ℝ := fun k ↦ if k = 0 then 10 else 8
    N 1 = 8 ∧ ∀ j ≤ (1 : ℕ), 0 ≤ N j := by
  intro N
  have h₀ : 0 ≤ N 0 := by norm_num [N]
  have hstep (k : ℕ) (hk : k < 1) : N (k + 1) = N k + 0 - 0 - 2 := by
    have : k = 0 := by omega
    subst k
    norm_num [N]
  have hbudget (j : ℕ) (hj : j ≤ 1) :
      (∑ _k ∈ Finset.range j, (0 + 2 : ℝ)) ≤ N 0 + ∑ _k ∈ Finset.range j, (0 : ℝ) := by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> norm_num [N, Finset.sum_range_succ]
  exact ⟨by norm_num [N], (nutrient_stock_nonneg_iff_prefix
    (input := fun _ ↦ 0) (loss := fun _ ↦ 0) (harvest := fun _ ↦ 2)
    h₀ (fun _ _ ↦ by norm_num) hstep).mpr hbudget⟩

-- Real stock goes 1 → -1 → 0. Both removal channels contribute to the first-season deficit;
-- a check of the terminal budget alone would miss it.
example :
    let N : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0
    let input : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
    let removal : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    (∀ k < 2, N (k + 1) = N k + input k - removal k - removal k) ∧
      N 1 < 0 ∧ 0 ≤ N 2 ∧
      N 0 + (∑ k ∈ Finset.range 1, input k) < (∑ k ∈ Finset.range 1, (removal k + removal k)) ∧
      N 0 + (∑ k ∈ Finset.range 2, input k) = (∑ k ∈ Finset.range 2, (removal k + removal k)) := by
  intro N input removal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> norm_num [N, input, removal]
  all_goals norm_num [N, input, removal, Finset.sum_range_succ]

end DomainsTest.EarthScience
