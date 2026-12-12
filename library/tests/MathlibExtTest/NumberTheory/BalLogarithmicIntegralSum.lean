/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BalLogarithmicIntegralSum

open Asymptotics Filter Finset Real
open scoped Topology

-- The lower endpoint is included, even at the first nonempty sum.
example (β : ℝ) : (∑ i ∈ Icc (2 : ℕ) 2, (i : ℝ) ^ (β - 1) / log i) =
    (2 : ℝ) ^ (β - 1) / log 2 := by simp

-- At β = 1 the power disappears, leaving the classical reciprocal-log sum.
example : (fun m : ℕ => ∑ i ∈ Icc 2 m, 1 / log i) ~[atTop] fun m : ℕ => m / log m := by
  simpa using MetaMathlibExt.sum_rpow_div_log_isEquivalent (β := 1) zero_lt_one

-- A negative summand exponent is allowed; its main term has coefficient two.
example : (fun m : ℕ => ∑ i ∈ Icc 2 m, (i : ℝ) ^ (-(1 / 2 : ℝ)) / log i) ~[atTop]
    fun m : ℕ => 2 * Real.sqrt m / log m := by
  convert MetaMathlibExt.sum_rpow_div_log_isEquivalent (β := 1 / 2) (by norm_num) using 1
  · norm_num
  · funext m
    rw [Real.sqrt_eq_rpow]
    ring

-- At β = 2, omitting the coefficient 1/2 gives a genuinely false equivalent.
example : ¬ (fun m : ℕ => ∑ i ∈ Icc 2 m, (i : ℝ) / log i) ~[atTop]
    (fun m : ℕ => (m : ℝ) ^ 2 / log m) := by
  intro h
  have good := MetaMathlibExt.sum_rpow_div_log_isEquivalent (β := 2) (by norm_num)
  norm_num at good
  have eqv := good.symm.trans h
  have hn : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 2 / log m ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm' : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    exact (div_pos (sq_pos_of_pos (zero_lt_one.trans hm')) (log_pos hm')).ne'
  have ratio := (isEquivalent_iff_tendsto_one hn).mp eqv
  have hc : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 1) := by
    refine ratio.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm' : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    change ((m : ℝ) ^ 2 / (2 * log m)) / ((m : ℝ) ^ 2 / log m) = 1 / 2
    field_simp [(zero_lt_one.trans hm').ne', (log_pos hm').ne']
  have := tendsto_nhds_unique hc tendsto_const_nhds
  norm_num at this
