/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.BidirectionalSearch
import Mathlib.Tactic.IntervalCases

/-!
# Tests for bidirectional search

* On the natural numbers with one action $x \mapsto x + 1$ and the goal $5$, the distance of $0$ is
  $5$, so for every schedule the two searches meet after $n$ rounds exactly when $n \ge 5$.
* With no goal they never meet.
* Forward layers $2^j$ and backward layers $1$: every schedule that follows Pohl's rule expands $5$
  states in five rounds, while five forward rounds expand $31$.
* Some schedule follows Pohl's rule for these layers.

The examples on the natural numbers take a schedule $\sigma$ and a number $n$ as arguments; the
example with Pohl's rule assumes a schedule that follows it. Every other hypothesis is proved.
-/

namespace CSLibExtTest.Planning.BidirectionalSearch

open Finset Cslib.Planning.Navigation Cslib.Planning.BidirectionalSearch

-- One action, from `x` to `x + 1`.
private def succStep : (x : ℕ) → Unit → ℕ := fun x _ => x + 1

private theorem relatesInSteps_succStep {x y : ℕ} {n : ℕ} :
    Relation.RelatesInSteps (Edge succStep) x y n ↔ y = x + n := by
  induction n generalizing y with
  | zero => simp [Relation.RelatesInSteps.zero_iff, eq_comm]
  | succ n ih =>
    rw [Relation.RelatesInSteps.succ_iff]
    constructor
    · rintro ⟨t, ht, a, rfl⟩
      rw [ih] at ht
      simp [succStep, ht]
      omega
    · rintro rfl
      exact ⟨x + n, ih.2 rfl, (), by simp [succStep]; omega⟩

private theorem distance_succStep_zero : distance succStep {5} 0 = 5 := by
  have hit : HitsIn succStep {5} 0 5 := ⟨5, rfl, relatesInSteps_succStep.2 rfl⟩
  obtain ⟨d, hd, hmem, hleast⟩ := distance_spec (show GoalReachable succStep {5} 0 from ⟨5, hit⟩)
  obtain ⟨g, hg, hrel⟩ := hmem
  rw [relatesInSteps_succStep] at hrel
  rw [Set.mem_singleton_iff] at hg
  have h5 : d = 5 := by omega
  rw [hd, h5]
  rfl

/-- On the natural numbers with one action $x \mapsto x + 1$ and the goal $5$, for every schedule
the searches meet after $n$ rounds exactly when $n \ge 5$. -/
example (σ : ℕ → Bool) (n : ℕ) :
    (∃ y, Relation.RelatesWithinSteps (Edge succStep) 0 y (Nat.count (fun j => σ j = true) n) ∧
        distance succStep {5} y ≤ (n - Nat.count (fun j => σ j = true) n : ℕ)) ↔ 5 ≤ n := by
  rw [exists_meet_iff_distance_le, distance_succStep_zero]
  exact_mod_cast Iff.rfl

/-- With no goal the searches never meet. -/
example (σ : ℕ → Bool) (n : ℕ) :
    ¬ ∃ y, Relation.RelatesWithinSteps (Edge succStep) 0 y (Nat.count (fun j => σ j = true) n) ∧
        distance succStep ∅ y ≤ (n - Nat.count (fun j => σ j = true) n : ℕ) := by
  rw [exists_meet_iff_distance_le]
  have : distance succStep (∅ : Set ℕ) 0 = ⊤ := by
    rw [distance_eq_top]
    rintro ⟨k, g, hg, -⟩
    exact hg
  rw [this]
  simp

/-- Forward layers $2^j$ and backward layers $1$: every schedule that follows Pohl's rule expands
$5$ states in five rounds, while five forward rounds expand $31$. -/
example {σ : ℕ → Bool} (hσ : PohlRule (fun j => 2 ^ j) (fun _ => 1) σ) :
    ∑ j ∈ range (Nat.count (fun u => σ u = true) 5), 2 ^ j +
        ∑ _j ∈ range (5 - Nat.count (fun u => σ u = true) 5), 1 = 5 ∧
      ∑ j ∈ range 5, 2 ^ j + ∑ _j ∈ range (5 - 5), 1 = 31 := by
  have h := isLeast_cost_of_pohlRule (fun u j hij => Nat.pow_le_pow_right two_pos hij)
    monotone_const hσ 5
  refine ⟨le_antisymm (h.2 ⟨0, by norm_num, by decide⟩) ?_, by decide⟩
  obtain ⟨k, hk, hC⟩ := h.1
  rw [hC]
  interval_cases k <;> decide

/-- Some schedule follows Pohl's rule for forward layers $2^j$ and backward layers $1$. -/
example : ∃ σ, PohlRule (fun j => 2 ^ j) (fun _ => 1) σ := exists_pohlRule _ _

end CSLibExtTest.Planning.BidirectionalSearch
