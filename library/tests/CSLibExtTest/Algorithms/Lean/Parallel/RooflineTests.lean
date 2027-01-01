/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.Roofline
import Mathlib.Tactic.NormNum

open Cslib.Algorithms.Lean.Parallel

-- Compute the minimum directly, without invoking either regime theorem. The intensities
-- 2, 4, and 5 are below, at, and above the ridge 12 / 3, respectively.
example : rooflineModel 12 3 (2 / 1) = 6 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

example : rooflineModel 12 3 (8 / 2) = 12 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

example : rooflineModel 12 3 (10 / 2) = 12 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

-- The total formula also evaluates at the zero-intensity boundary.
example : rooflineModel 12 3 0 = 0 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

-- The model can be used as a function of intensity on the physical domain.
example : MonotoneOn (rooflineModel 12 3) (Set.Ioi 0) := by
  intro x _ y _ hxy
  rw [rooflineModel_eq_min, rooflineModel_eq_min]
  exact min_le_min_left _ (mul_le_mul_of_nonneg_left hxy (by norm_num))

-- Regime client: the bandwidth term is the value of the model and is less than the peak.
example : rooflineModel 12 3 (2 / 1) = 6 ∧ (3 : ℝ) * (2 / 1) < 12 := by
  have below : (2 : ℝ) / 1 < 12 / 3 := by norm_num
  have h := rooflineModel_of_lt_ridge (by norm_num : (0 : ℝ) < 3) below
  exact ⟨h.1.trans (by norm_num), h.2⟩

-- Eight operations in two bytes give intensity 4, exactly on the ridge: both roofs give 12.
example : rooflineModel 12 3 (8 / 2) = 12 ∧ (3 : ℝ) * (8 / 2) = 12 := by
  have ridge : (12 : ℝ) / 3 = 8 / 2 := by norm_num
  exact ⟨rooflineModel_of_ridge_le (by norm_num) ridge.le, by norm_num⟩

-- Ten operations in two bytes give intensity 5. The bandwidth term is 15, but the roof is 12.
example : rooflineModel 12 3 (10 / 2) = 12 ∧ (3 : ℝ) * (10 / 2) = 15 := by
  have above : (12 : ℝ) / 3 < 10 / 2 := by norm_num
  exact ⟨rooflineModel_of_ridge_le (by norm_num) above.le, by norm_num⟩

-- A client can classify a run doing four operations per DRAM byte without cancelling a quotient.
example (traffic : ℝ) (traffic_pos : 0 < traffic) :
    rooflineModel 12 3 (4 * traffic / traffic) = 12 := by
  rw [rooflineModel_of_traffic (by norm_num : (0 : ℝ) < 3) traffic_pos]
  norm_num

-- The roofline bound on the machine with peak rate 12 and bandwidth 3, for a kernel doing
-- 8 operations over 8 bytes: intensity 1, below the ridge 4, where the roofline is 3.
example : rooflineModel 12 3 (8 / 8) = 3 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

-- A run taking time 3 is no faster than either roof allows, and its rate 8 / 3 is at most 3.
example : (8 : ℝ) / 3 ≤ rooflineModel 12 3 (8 / 8) :=
  ((roofline_bound (peak := 12) (bandwidth := 3) (by norm_num) (by norm_num)).1 8 8
    (by norm_num) (by norm_num)).1 3 (by norm_num) (by norm_num) (by norm_num)

-- Perfect overlap: the time max (8 / 12) (8 / 3) = 8 / 3 attains the roofline 3.
example : (8 : ℝ) / max (8 / 12) (8 / 3) = 3 := by
  rw [((roofline_bound (peak := 12) (bandwidth := 3) (by norm_num) (by norm_num)).1 8 8
    (by norm_num) (by norm_num)).2.1, rooflineModel_eq_min]
  norm_num [min_def]

-- No overlap: the time 8 / 12 + 8 / 3 = 10 / 3 gives the rate 12 / 5, below the roofline 3.
example : (8 : ℝ) / (8 / 12 + 8 / 3) < 3 :=
  calc (8 : ℝ) / (8 / 12 + 8 / 3) < rooflineModel 12 3 (8 / 8) :=
        ((roofline_bound (peak := 12) (bandwidth := 3) (by norm_num) (by norm_num)).1 8 8
          (by norm_num) (by norm_num)).2.2
    _ = 3 := by
        rw [rooflineModel_eq_min]
        norm_num [min_def]

-- The traffic hypothesis cannot be dropped: time 1 is no faster than the 8 operations at the
-- peak rate, but faster than the 8 bytes at the peak bandwidth, and the rate 8 exceeds the roof.
example : (8 : ℝ) / 12 ≤ 1 ∧ ¬ (8 : ℝ) / 3 ≤ 1 ∧ ¬ (8 : ℝ) / 1 ≤ rooflineModel 12 3 (8 / 8) := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

-- The compute hypothesis cannot be dropped: 24 operations over 2 bytes (intensity 12, roof 12)
-- in time 1 respect the bandwidth but not the peak rate, and the rate 24 exceeds the roof.
example : ¬ (24 : ℝ) / 12 ≤ 1 ∧ (2 : ℝ) / 3 ≤ 1 ∧ ¬ (24 : ℝ) / 1 ≤ rooflineModel 12 3 (24 / 2) := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

-- Below the ridge the roofline is the bandwidth term, at and above it the peak rate.
example : rooflineModel 12 3 1 = 3 ∧ rooflineModel 12 3 4 = 12 :=
  ⟨((roofline_bound (peak := 12) (bandwidth := 3) (by norm_num) (by norm_num)).2.1 1
      ⟨by norm_num, by norm_num⟩).1.trans (by norm_num),
    (roofline_bound (peak := 12) (bandwidth := 3) (by norm_num) (by norm_num)).2.2.1 4
      (by norm_num)⟩

-- Strictly increasing up to the ridge: intensity 2 beats intensity 1.
example : rooflineModel 12 3 1 < rooflineModel 12 3 2 :=
  (roofline_bound (peak := 12) (bandwidth := 3) (by norm_num) (by norm_num)).2.2.2.2.2
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

-- The ridge is the right endpoint: intensities 4 and 5 both give the peak rate 12.
example : ¬ StrictMonoOn (rooflineModel 12 3) (Set.Ioc 0 5) := by
  intro h
  have h45 := h (show (4 : ℝ) ∈ Set.Ioc 0 5 by norm_num) (show (5 : ℝ) ∈ Set.Ioc 0 5 by norm_num)
    (by norm_num)
  rw [rooflineModel_eq_min, rooflineModel_eq_min] at h45
  norm_num [min_def] at h45
