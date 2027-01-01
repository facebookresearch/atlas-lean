/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Bounded response from a dropping rank

If a pending request's natural-valued rank strictly drops
at every step where no goal has occurred yet, then a goal
occurs within the initial rank bound.
-/

@[expose] public section

namespace Robotics.Hybrid

/-- Bounded response from a dropping rank. On an infinite
run with a pending request at step `i`, let `ρ k` be the
pending-request rank at step `k`. If the rank strictly
drops at every step where no goal has occurred yet, then
a goal occurs at some step `j` with
`i ≤ j ≤ i + ρ i`. -/
theorem exists_goal_of_rank_drops {goal : ℕ → Prop}
    {ρ : ℕ → ℕ} {i : ℕ}
    (hdrop : ∀ k, i ≤ k →
      (∀ j, i ≤ j → j ≤ k → ¬ goal j) → ρ (k + 1) < ρ k) :
    ∃ j, i ≤ j ∧ j ≤ i + ρ i ∧ goal j := by
  by_contra h
  have bound (k : ℕ) (hk : i ≤ k) (hle : k ≤ i + ρ i + 1) : k + ρ k ≤ i + ρ i := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have := hdrop k hk fun j hij hjk hg => h ⟨j, hij, by omega, hg⟩
      exact le_trans (by omega) (ih (by omega))
  have := bound (i + ρ i + 1) (by omega) le_rfl
  omega

end Robotics.Hybrid
