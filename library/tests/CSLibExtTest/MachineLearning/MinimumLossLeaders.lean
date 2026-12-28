/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MinimumLossLeaders
import Mathlib.Tactic

open Cslib.MachineLearning.MinimumLossLeaders Finset

-- With three experts the sole loss rotates. A leader can return: at time 3 all scores are one.
private def rotate (t : ℕ) (i : Fin 3) : Bool := decide (i.val = t % 3)

example : leaders rotate 0 = univ ∧ leaders rotate 1 = {1, 2} ∧ leaders rotate 2 = {2} ∧
    leaders rotate 3 = univ ∧ best rotate 3 = 1 := by decide

-- Uniform leader selection pays exactly H₃ = 1/3 + 1/2 + 1 in this full level.
-- Choosing the least tied leader loses on all three rounds of the same history.
example : (∑ t ∈ range 3, (((leaders rotate t).filter (fun i => rotate t i = true)).card : ℝ) /
    (leaders rotate t).card) = 11 / 6 := by
  have sizes : (leaders rotate 0).card = 3 ∧ (leaders rotate 1).card = 2 ∧
      (leaders rotate 2).card = 1 := by decide
  have charges (t : ℕ) : (t < 3) → ((leaders rotate t).filter (fun i => rotate t i = true)).card = 1 :=
    fun ht => by interval_cases t <;> decide
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num [sizes.1, sizes.2.1, sizes.2.2, charges]

example : ∀ t < 3, (⟨t % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) ∈ leaders rotate t ∧
    rotate t ⟨t % 3, Nat.mod_lt _ (by decide)⟩ = true := by
  intro t ht; interval_cases t <;> decide

-- With one expert, even a sequence made entirely of losses costs exactly the best fixed loss.
example : (∑ t ∈ range 5, (((leaders (n := 1) (fun _ _ => true) t).filter
    (fun _ => True)).card : ℝ) / (leaders (n := 1) (fun _ _ => true) t).card) = 5 ∧
    best (n := 1) (fun _ _ => true) 5 = 5 := by
  have nonempty (t : ℕ) : leaders (n := 1) (fun _ _ => true) t = univ := by
    ext i; fin_cases i; simp [leaders, best, Finset.univ_unique]
  constructor
  · simp [nonempty]
  · decide

-- The public uniform bound is a single harmonic inequality, not a pair of bounds.
example {n : ℕ} [NeZero n] (b : ℕ → Fin n → Bool) (T : ℕ) :
    (∑ t ∈ range T, (((leaders b t).filter fun i => b t i = true).card : ℝ) / (leaders b t).card) ≤
      (harmonic n : ℝ) * best b T + harmonic n - 1 :=
  uniform_bound b T
