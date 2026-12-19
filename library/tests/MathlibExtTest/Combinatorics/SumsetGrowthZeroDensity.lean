/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SumsetGrowthZeroDensity
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
# Sumsets of the squares

The infinite, zero-density set of squares meets the hypotheses without assuming either
hypothesis in the example. Its inclusion of zero also tests the positive-interval convention.
-/

open Filter Topology Finset
open scoped Pointwise
open MathlibExt.Combinatorics.SumsetGrowthZeroDensityErdosProblem245Wanted

private abbrev squares : Set ℕ := Set.range (fun k : ℕ => k ^ 2)

private lemma square_count (N : ℕ) : (squares ∩ Set.Icc 1 N).ncard ≤ N.sqrt + 1 := by
  classical
  let F := (range (N.sqrt + 1)).image (fun k : ℕ => k ^ 2)
  have hsub : squares ∩ Set.Icc 1 N ⊆ (F : Set ℕ) := by
    rintro _ ⟨⟨k,rfl⟩, -, hub⟩
    exact mem_image.mpr ⟨k, mem_range.mpr (by
      have := Nat.le_sqrt.mpr (show k*k ≤ N by simpa [pow_two] using hub)
      omega), rfl⟩
  have hh := Set.ncard_le_ncard hsub F.finite_toSet
  rw [Set.ncard_coe_finset] at hh
  exact hh.trans ((card_image_le).trans (by simp))

private lemma squares_sparse : Tendsto (fun N : ℕ =>
    ((squares ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  refine ⟨(k+1)^2, fun N hN => ?_⟩
  have hroot : k+1 ≤ N.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hN)
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by nlinarith [hN])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hp]
  have hr : (k : ℝ) + 1 ≤ N.sqrt := by exact_mod_cast hroot
  have hs : (N.sqrt : ℝ) * N.sqrt ≤ N := by exact_mod_cast Nat.sqrt_le N
  have hc : ((squares ∩ Set.Icc 1 N).ncard : ℝ) ≤ N.sqrt + 1 := by exact_mod_cast square_count N
  have h₁ := (div_lt_iff₀ hε).mp hk
  have h₂ : 2 < ε * N.sqrt := by nlinarith [mul_le_mul_of_nonneg_left hr hε.le]
  nlinarith [mul_lt_mul_of_pos_right h₂ (show (0 : ℝ) < N.sqrt by linarith),
    mul_le_mul_of_nonneg_left hs hε.le]

example : ∃ᶠ N : ℕ in atTop,
    (5/2 : ℝ) * (squares ∩ Set.Icc 1 N).ncard < ((squares + squares) ∩ Set.Icc 1 N).ncard := by
  have hm : StrictMono (fun k : ℕ => k ^ 2) := strictMono_nat_of_lt_succ fun k => by
    calc k ^ 2 < k ^ 2 + (2 * k + 1) := by omega
      _ = (k + 1) ^ 2 := by ring
  have hi : squares.Infinite := Set.infinite_range_of_injective hm.injective
  simpa only [show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num] using
    sumsetRatioLimsupAtLeastThree_holds squares hi squares_sparse (1 / 2) (by norm_num)
