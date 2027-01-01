/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.RestartSchedules
import CSLibExt.MachineLearning.DoublingTrick

/-!
# What restarts cost: examples

* For $q = 2$ and $a = 1/2$, `restart_power` gives the bound $(2 + \sqrt2)\,c\sqrt T$ of
  `DoublingTrick.sum_range_le_of_epoch_bounds` under the same hypothesis.
* For linear block bounds and every real $q \ge 2$, $C(1,q)=q$.
* For blocks of lengths $3^k$, if every block prefix has nonpositive sum, then every sum over
  the first $T \ge 1$ rounds is at most $0$.
* The start of block $3$: $S_3 = 7$ for the lengths $2^k$, $S_3 = 6 + 8 = 14$ for the
  lengths $2^{k+1}$, and $S_3 = 2 + 4 + 16 = 22$ for the lengths $2^{2^k}$.
* For $K = 1$ in `ogd_restarts`: regret $5/2$ for the restarts against $3/2$ for the tuned step.
-/

namespace CSLibExtTest.MachineLearning.RestartSchedules

open Finset Real Cslib.MachineLearning Cslib.MachineLearning.RestartSchedules

/-- Restarts on blocks of lengths `2^k` with square-root block bounds give the bound of
`DoublingTrick.sum_range_le_of_epoch_bounds`, from its hypothesis. -/
example (r : ℕ → ℝ) (c : ℝ)
    (h : ∀ j k, k ≤ 2 ^ j → ∑ t ∈ Ico (2 ^ j - 1) (2 ^ j - 1 + k), r t ≤ c * √((2 : ℝ) ^ j))
    {T : ℕ} (hT : 1 ≤ T) : ∑ t ∈ range T, r t ≤ (2 + √2) * c * √T := by
  have hS : ∀ j, blockStart (2 ^ ·) j = 2 ^ j - 1 := fun j => by
    rw [blockStart, Nat.geomSum_eq (le_refl 2)]
    simp
  have hg : ∀ k, ∀ n ≤ 2 ^ k,
      ∑ t ∈ range n, r (blockStart (2 ^ ·) k + t) ≤ c * (((2 : ℕ) : ℝ) ^ k) ^ (1 / 2 : ℝ) := by
    intro k n hn
    have := h k n hn
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at this
    rw [hS k]
    push_cast
    rw [← Real.sqrt_eq_rpow]
    exact this
  have := (restart_power (le_refl 2) (by norm_num : (0 : ℝ) < 1 / 2)).1 r hg T hT
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, (restartConstant_half (by norm_num : (1 : ℝ) < 2)).2.2.1,
    ← Real.sqrt_eq_rpow] at this
  linarith

/-- For linear block bounds and every real `q ≥ 2`, the constant is `q`. -/
example (q : ℝ) (hq : 2 ≤ q) : restartConstant 1 q = q := by
  have : q - 1 ≠ 0 := by linarith
  simp only [restartConstant, Real.rpow_one]
  field_simp

/-- For blocks of lengths `3^k`, if every block prefix has nonpositive sum, so does the sum
over the first `T ≥ 1` rounds. -/
example (g : ℕ → ℝ) (hg : ∀ k, ∀ n ≤ 3 ^ k, ∑ t ∈ range n, g (blockStart (3 ^ ·) k + t) ≤ 0)
    (T : ℕ) (hT : 1 ≤ T) : ∑ t ∈ range T, g t ≤ 0 := by
  have := (restart_power (q := 3) (by norm_num) (c := 0) (by norm_num : (0 : ℝ) < 1 / 2)).1 g
    (by simpa using hg) T hT
  simpa using this

/-- The start of block `3` for the three schedules. -/
example : blockStart (2 ^ ·) 3 = 7 ∧ blockStart (fun j => 2 ^ (j + 1)) 3 = 14 ∧
    blockStart (fun j => 2 ^ 2 ^ j) 3 = 22 := by
  simp [blockStart, sum_range_succ]

/-- For `K = 1`: regret `5/2` for the restarted learner against `3/2` for the step `1/2`. -/
example :
    OnlineConvexLowerBound.regret 4 (restarted (4 ^ ·) fun k => ogdAlg 2 1 ((1 / 2) ^ k)) 2 1
        (fun _ => true) = 5 / 2 ∧
      OnlineConvexLowerBound.regret 4 (ogdAlg 2 1 (1 / 2)) 2 1 (fun _ => true) = 3 / 2 := by
  obtain ⟨h1, h2, -⟩ := ogd_restarts 1
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end CSLibExtTest.MachineLearning.RestartSchedules
