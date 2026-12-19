/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.UniformConvergenceCriteria

open Filter Set Topology

-- Comparison: `x / (n + 1)` is within `1 / (n + 1)` of zero on `[0, 1]`.
example : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ x / (n + 1)) 0 atTop (Icc 0 1) := by
  refine Real.tendstoUniformlyOn_of_abs_sub_le (g := fun n _ ↦ 1 / ((n : ℝ) + 1))
    (tendsto_one_div_add_atTop_nhds_zero_nat.tendstoUniformlyOn_const _) fun n x hx ↦ ?_
  rw [Pi.zero_apply, sub_zero, abs_of_nonneg (by have := hx.1; positivity)]
  exact div_le_div_of_nonneg_right hx.2 (by positivity)

-- Squeeze: a sequence between `F` and `F + 1 / (n + 1)` converges uniformly to `F`.
example (g : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (hg1 : ∀ n x, F x ≤ g n x)
    (hg2 : ∀ n x, g n x ≤ F x + 1 / ((n : ℝ) + 1)) :
    TendstoUniformlyOn g F atTop univ := by
  have hnull : TendstoUniformlyOn (fun (n : ℕ) (_ : ℝ) ↦ 1 / ((n : ℝ) + 1)) 0 atTop univ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.tendstoUniformlyOn_const _
  refine Real.tendstoUniformlyOn_of_le_of_le (f := fun _ ↦ F)
    (h := fun n x ↦ F x + 1 / ((n : ℝ) + 1)) ?_ ?_
    (fun n x _ ↦ hg1 n x) (fun n x _ ↦ hg2 n x)
  · exact Real.tendstoUniformlyOn_of_abs_sub_le hnull fun n x _ ↦ by simp; positivity
  · refine Real.tendstoUniformlyOn_of_abs_sub_le hnull fun n x _ ↦ ?_
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]

-- Increasing functions: `x / (n + 1)` vanishes at `0` and its value at `1` tends to `0`.
example : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ x / (n + 1)) 0 atTop (Icc 0 1) :=
  Real.tendstoUniformlyOn_zero_of_monotoneOn
    (fun (n : ℕ) (x : ℝ) _ (y : ℝ) _ hxy ↦ div_le_div_of_nonneg_right hxy (by positivity))
    (fun n ↦ zero_div _) tendsto_one_div_add_atTop_nhds_zero_nat

-- Averages of the identity on `[0, 1]`, extended by the constants `0` and `1`.
example : TendstoUniformlyOn
    (fun (n : ℕ) x ↦ ((n : ℝ) / 2) * ∫ t in (x - 1 / n)..(x + 1 / n), max 0 (min 1 t)) id atTop
    (Icc 0 1) :=
  (Real.continuous_and_tendstoUniformlyOn_average zero_le_one continuousOn_id
    (fun x hx ↦ by simp [hx.1, hx.2]) (fun x hx ↦ by simp [hx.le, (hx.trans zero_lt_one).le])
    (fun x hx ↦ by simp [hx.le])).2

-- The geometric series on `[-1/2, 1/2]`.
example : TendstoUniformlyOn (fun n (x : ℝ) ↦ ∑ k ∈ Finset.range n, x ^ k)
    (fun x ↦ 1 / (1 - x)) atTop (Icc (-(1 / 2)) (1 / 2)) :=
  Real.tendstoUniformlyOn_geom_sum_Icc (by norm_num) (by norm_num)

-- Not even the pointwise sum is a uniform limit on `(-1, 1)`.
example : ¬ TendstoUniformlyOn (fun n (x : ℝ) ↦ ∑ k ∈ Finset.range n, x ^ k)
    (fun x ↦ 1 / (1 - x)) atTop (Ioo (-1) 1) :=
  Real.not_tendstoUniformlyOn_geom_sum_Ioo _

-- Monotone distance: `f n x = x / (n + 1)` on `[0, 1]`, whose distance to `0` decreases.
example : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ x / (n + 1)) 0 atTop (Icc 0 1) := by
  refine Real.tendstoUniformlyOn_Icc_of_monotone_abs_sub (fun n ↦ by fun_prop)
    continuousOn_const (fun x _ ↦ ?_) (fun x hx ↦ Or.inr fun m n hmn ↦ ?_)
  · simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul x
  · simp only [Pi.zero_apply, sub_zero, abs_div, abs_of_nonneg hx.1]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left hx.1 (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
