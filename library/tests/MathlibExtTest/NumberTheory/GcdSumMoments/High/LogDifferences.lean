/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.LogDifferences

open MetaMathlibExt Finset
open scoped ComplexConjugate

private noncomputable def u (t : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Complex.exp (-(Real.log n : ℂ) * Complex.I * t)

private noncomputable def d (t : ℝ) (n : ℕ) := u t n * conj (u t (n + 1))

example : ‖∑ n ∈ Ico 2 4, d 4 n‖ * 2 ≤ 4100 := by
  have h := (norm_sum_log_differences (M := 2) (B := 4) (h := 1) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (0 : ℝ) < 4)).1 (by norm_num)
  norm_num [d, u] at h ⊢
  exact h

example : ‖∑ n ∈ Ico 2 4, d 8 n * conj (d 8 (n + 2))‖ ≤ 400 * Real.sqrt 4 := by
  have h := (norm_sum_log_differences (M := 2) (B := 4) (h := 1) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (0 : ℝ) < 8)).2
    2 (by decide) (by decide) (by norm_num)
  norm_num [u, d] at h ⊢
  exact h
