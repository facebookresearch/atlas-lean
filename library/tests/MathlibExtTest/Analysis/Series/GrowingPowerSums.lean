/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.GrowingPowerSums
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter Finset Real
open scoped Topology

-- Lebl asks for the limit at each fixed positive integer exponent; exponent zero is derived here.
example (k : ℕ) : Tendsto (fun n : ℕ => (∑ j ∈ range n, ((j : ℝ) + 1) ^ k) /
    (n : ℝ) ^ (k + 1)) atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
  have h := Real.tendsto_power_grid_sublinear (m := fun _ => k)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop k)
  apply (h.div_const ((k : ℝ) + 1)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [div_pow, ← sum_div, pow_succ]
  field_simp

-- Even an unbounded exponent, such as the integer square root, admits the relative integral
-- approximation when it grows more slowly than the number n of subintervals (mesh width 1/n).
example : Tendsto (fun n : ℕ => ((n.sqrt : ℝ) + 1) / n *
    ∑ j ∈ range n, (((j : ℝ) + 1) / n) ^ n.sqrt) atTop (𝓝 1) := by
  apply Real.tendsto_power_grid_sublinear (m := Nat.sqrt)
  have h := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ h
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_div_of_nonneg_right (Real.nat_sqrt_le_real_sqrt (a := n)) hp.le).trans
  change √(n : ℝ) / n ≤ 1 / √(n : ℝ)
  rw [div_le_div_iff₀ hp (Real.sqrt_pos_of_pos hp), ← sq, Real.sq_sqrt hp.le, one_mul]

-- For linear growth the integral predicts an unaveraged sum n/(n+1) tending to one.
-- The true limit is strictly larger, so the sublinear result cannot just be extended to m=n.
example : let S := fun n : ℕ => ∑ j ∈ range n, (((j : ℝ) + 1) / n) ^ n
    Tendsto S atTop (𝓝 (1 - exp (-1))⁻¹) ∧ ¬ Tendsto S atTop (𝓝 1) := by
  intro S
  have hm : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_self (Nat.cast_ne_zero.mpr hn.ne')
  have h := Real.tendsto_power_grid_linear (m := id) zero_lt_one hm
  refine ⟨h, fun hwrong => ?_⟩
  have he := tendsto_nhds_unique h hwrong
  have hp : 0 < (1 - exp (-1)) := sub_pos.mpr (by simp)
  have hlt : 1 < (1 - exp (-1))⁻¹ := by
    rw [← one_div, lt_div_iff₀ hp]; linarith [exp_pos (-1)]
  exact (ne_of_gt hlt) he

-- An exponent offset by one gives the same endpoint profile as m_n=2n, not the λ=1 limit.
example : Tendsto (fun n : ℕ => ∑ j ∈ range n, (((j : ℝ) + 1) / n) ^ (2 * n + 1))
    atTop (𝓝 (1 - exp (-2))⁻¹) := by
  apply Real.tendsto_power_grid_linear (m := fun n => 2 * n + 1) (by norm_num : 0 < (2 : ℝ))
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_add 2
  apply (show Tendsto _ atTop (𝓝 (2 : ℝ)) from by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp
