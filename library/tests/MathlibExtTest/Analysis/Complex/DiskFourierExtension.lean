/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.DiskFourierExtension

open Complex Filter Metric Topology
open scoped NNReal

-- The uniform assertion includes boundary points, even on a disk larger than the unit disk.
example {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖ * (2 : ℝ) ^ n)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, a n * (2 : ℂ) ^ n) atTop
      (𝓝 (∑' n : ℕ, a n * (2 : ℂ) ^ n)) := by
  have h := uniform_power_series_on_closed_disk (c := a) (R := 2) (by simpa using ha)
  exact h.1.tendsto_at (by norm_num [mem_closedBall_zero_iff])

-- A single nonreal coefficient at frequency one must give that value at the boundary point 1.
example : ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ AnalyticOnNhd ℂ f (ball 0 1) ∧
    f 1 = I := by
  let c (k : ℤ) : ℂ := if k = 1 then I else 0
  have hn (k : ℤ) (hk : k < 0) : c k = 0 := by simp [c, show k ≠ 1 by omega]
  have hc : Summable (fun n : ℕ => ‖c n‖) := by
    simpa [c, apply_ite] using (hasSum_ite_eq (1 : ℕ) (1 : ℝ)).summable
  obtain ⟨f, hf, ha, hs⟩ := exists_disk_extension_of_one_sided_fourier hn hc
  have h : HasSum c (f 1) := by simpa using (hs 0).2
  exact ⟨f, hf, ha, h.unique (hasSum_ite_eq (1 : ℤ) I)⟩

-- The nonnegative series gives the same boundary value at an arbitrary angle.
example {c : ℤ → ℂ} (hn : ∀ k < 0, c k = 0) (hc : Summable (fun n : ℕ => ‖c n‖)) (θ : ℝ) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 1) ∧
      (∑' n : ℕ, c n * exp (n * (θ * I))) = f (exp (θ * I)) := by
  obtain ⟨f, _, ha, hb⟩ := exists_disk_extension_of_one_sided_fourier hn hc
  exact ⟨f, ha, (hb θ).1.tsum_eq⟩
