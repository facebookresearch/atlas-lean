/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.KeepingABaseline

/-!
# Tests for exploring while keeping a fraction of a known baseline

* A run with exact numbers: rewards `1`, lower bounds `L n = n - 1`, `μ₀ = α = 1/2`. The wrapper
  plays the system in use for five rounds, then lets the algorithm act; after six rounds the
  algorithm has acted once, and the total `1 + 5/2` is at least `(1 - α) μ₀ 6 = 3/2`.
* `α` near `1`: with `α = 9/10`, `μ₀ = μ* = 1`, rewards `1` and exact lower bounds `L n = n`
  (`c = 0`), the system in use is played at most once, at any horizon.
* The bound for `μ₀ = α = 1/2`, `μ* = 1` and `c = 1` is `B = 10/3`.
-/

namespace CSLibExtTest.MachineLearning.KeepingABaseline

open Finset Cslib.MachineLearning.KeepingABaseline

/-- A run with exact numbers: after six rounds the algorithm has acted once and the system in use
five times. -/
example : baselineState (fun n ↦ (n : ℝ) - 1) (1 / 2) (1 / 2) 6 = (1, 5) := by
  simp [baselineState]
  norm_num

/-- The same run satisfies the constraint at round six. -/
example : (1 - 1 / 2 : ℝ) * (1 / 2) * 6 ≤
    ∑ _j ∈ range (baselineState (fun n ↦ (n : ℝ) - 1) (1 / 2) (1 / 2) 6).1, (1 : ℝ) +
      1 / 2 * (baselineState (fun n ↦ (n : ℝ) - 1) (1 / 2) (1 / 2) 6).2 :=
  (keeping_a_baseline_safe (fun _ ↦ 1) (fun n ↦ (n : ℝ) - 1) (by norm_num) (by norm_num)
    (fun _ ↦ zero_le_one) (fun n ↦ by simp) 6).2.trans_eq (by ring)

/-- `α` near `1`: with `α = 9/10`, exact lower bounds and `μ₀ = μ* = 1`, the system in use is
played at most once. -/
example (T : ℕ) : (baselineState (fun n ↦ (n : ℝ)) 1 (9 / 10) T).2 ≤ 1 := by
  have h := (keeping_a_baseline_regret (fun _ ↦ 1) (fun n ↦ (n : ℝ)) (c := 0) one_pos
    (by norm_num : (0 : ℝ) < 9 / 10) le_rfl (fun n ↦ by simp) (fun n ↦ by simp) T).1
  norm_num at h
  have : ((baselineState (fun n ↦ (n : ℝ)) 1 (9 / 10) T).2 : ℝ) < 2 := by linarith
  exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)

/-- The bound for `μ₀ = α = 1/2`, `μ* = 1` and `c = 1`. -/
example : 1 + ((1 : ℝ) ^ 2 / (4 * (1 / 2 * (1 / 2) + (1 - 1 / 2))) + (1 - 1 / 2) * (1 / 2)) /
    (1 / 2 * (1 / 2)) = 10 / 3 := by
  norm_num

end CSLibExtTest.MachineLearning.KeepingABaseline
