/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.CauchyCriteria

/-! # Concrete sequences for the Cauchy criteria -/

open Filter Topology

namespace CauchyCriteriaTest

private noncomputable def halfPow (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

-- The successive distances are exactly halved.
example : CauchySeq halfPow := by
  apply Metric.cauchySeq_of_dist_succ_le_mul_dist (r := 1 / 2) (by norm_num) (by norm_num)
  intro n
  have h : halfPow (n + 1) - halfPow (n + 2) = (1 / 2) * (halfPow n - halfPow (n + 1)) := by
    simp only [halfPow, pow_succ]; ring
  rw [Real.dist_eq, Real.dist_eq, h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private noncomputable def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private noncomputable def zig (n : ℕ) : ℝ := if Even n then -step n else step n
private lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
private lemma abs_zig (n : ℕ) : |zig n| = step n := by
  simp only [zig]; split <;> simp [abs_of_pos (step_pos n)]

private lemma zig_cauchy : CauchySeq zig := by
  have h : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply Metric.cauchySeq_of_dist_le_add_of_tendsto_zero h h
  intro m n
  simpa only [Real.dist_eq, abs_zig] using abs_sub (zig m) (zig n)

example : CauchySeq zig := zig_cauchy

-- Both signs really occur arbitrarily late; no limit is assumed here.
example : Tendsto zig atTop (𝓝 0) := by
  apply Metric.tendsto_zero_of_cauchySeq_of_both_signs zig_cauchy
  intro N
  exact ⟨⟨2 * N, by omega, by simp [zig, step_pos]⟩,
    ⟨2 * N + 1, by omega, by simp [zig, step_pos]⟩⟩

-- A constant sequence satisfies the bound for all indices, including k = 0.
example : CauchySeq (fun _ : ℕ ↦ (3 : ℝ)) := by
  apply (Metric.cauchySeq_and_const_of_quadratic_denominator (x := fun _ ↦ 3) ?_).1
  intro n k
  simp only [sub_self, abs_zero]; positivity

-- The constancy conclusion rules out even a single exceptional term.
example : ¬ ∀ n k : ℕ, |(if n = 0 then 0 else 1 : ℝ) - (if k = 0 then 0 else 1)| ≤
    (n + 1 : ℝ) / (k + 1 : ℝ) ^ 2 := by
  intro h
  have he := (Metric.cauchySeq_and_const_of_quadratic_denominator
    (x := fun n ↦ if n = 0 then 0 else 1) h).2 1
  norm_num at he

end CauchyCriteriaTest
