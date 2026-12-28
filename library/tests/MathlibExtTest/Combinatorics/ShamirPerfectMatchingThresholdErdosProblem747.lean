/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ShamirPerfectMatchingThresholdErdosProblem747
import Mathlib.Tactic.NormNum

public section

open Filter Topology
open MathlibExt.Combinatorics.ShamirPerfectMatchingThresholdErdosProblem747Wanted

-- At twice the threshold scale the probability eventually exceeds three quarters.
private theorem twiceScale_probability_test : ∀ᶠ n : ℕ in atTop,
    (3 / 4 : ℝ) < matchingProbability n ⌈2 * n * Real.log n⌉₊ := by
  have h := matchingAboveThreshold_holds 1 (by norm_num)
  norm_num only [one_add_one_eq_two] at h
  exact h.eventually_const_lt (by norm_num)

-- The median edge count eventually lies within ten percent of the threshold scale.
private theorem median_ten_percent_test : ∀ᶠ n : ℕ in atTop,
    9 / 10 * (n * Real.log n) < (matchingThreshold n : ℝ) ∧
      (matchingThreshold n : ℝ) < 11 / 10 * (n * Real.log n) := by
  have h := matchingThresholdAsymptotic_holds
  change Tendsto (fun n : ℕ => (matchingThreshold n : ℝ) / (n * Real.log n)) atTop (𝓝 1) at h
  filter_upwards [h.eventually_const_lt (by norm_num : (9 / 10 : ℝ) < 1),
    h.eventually_lt_const (by norm_num : (1 : ℝ) < 11 / 10), eventually_ge_atTop 2] with n hl hu hn
  have hlog := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  have hpos : 0 < (n : ℝ) * Real.log n := mul_pos (Nat.cast_pos.mpr (by omega)) hlog
  exact ⟨(lt_div_iff₀ hpos).mp hl, (div_lt_iff₀ hpos).mp hu⟩
