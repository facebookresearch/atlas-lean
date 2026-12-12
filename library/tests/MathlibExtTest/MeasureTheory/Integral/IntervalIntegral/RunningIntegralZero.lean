/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Integral.IntervalIntegral.RunningIntegralZero
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the positive zero of a running integral

The integrand `q s = s - 1` is continuous and strictly increasing with `q 0 = -1 < 0`, and
`∫ s in 0..t, q s = t ^ 2 / 2 - t`, which tends to `∞`. Its unique positive zero is `t = 2`, where
`q 2 = 1 > 0`. The existence statement is also applied to `s ↦ s ^ 2 - 1`, whose running integral
is `t ^ 3 / 3 - t`.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace MathlibExtTest.RunningIntegralZero

open MathlibExt.RunningIntegralZero

/-- **Running integral of `s - 1`.** The running integral of `s ↦ s - 1` is `t ^ 2 / 2 - t`. -/
theorem integral_sub_one (t : ℝ) : ∫ s in (0 : ℝ)..t, (s - 1) = t ^ 2 / 2 - t := by
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s : ℝ => s).intervalIntegrable 0 t) intervalIntegrable_const,
    integral_id]
  simp

/-- **The running integral of `s - 1` diverges.** The running integral of `s ↦ s - 1` tends to `∞`.
-/
theorem tendsto_integral_sub_one :
    Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, (s - 1)) atTop atTop := by
  simp only [integral_sub_one]
  refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right atTop (-2) tendsto_id)
  simp only [id]
  nlinarith [sq_nonneg (t - 2)]

/-- **The unique positive zero is `2`.** `existsUnique_pos_integral_eq_zero` applies to
`s ↦ s - 1`, and its zero is `t = 2`. -/
example : ∃! t : ℝ, 0 < t ∧ ∫ s in (0 : ℝ)..t, (s - 1) = 0 :=
  existsUnique_pos_integral_eq_zero (by fun_prop) (fun a _ b _ hab => by simpa using hab)
    (by norm_num) tendsto_integral_sub_one

/-- The zero given by `existsUnique_pos_integral_eq_zero` for `s ↦ s - 1` is `2`. -/
example (t : ℝ) (ht : 0 < t) (h : ∫ s in (0 : ℝ)..t, (s - 1) = 0) : t = 2 := by
  rw [integral_sub_one] at h
  have : t * (t - 2) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h2
  · linarith
  · linarith

/-- `pos_of_integral_eq_zero` at `t = 2` for `s ↦ s - 1`: the integrand `q 2 = 1` is positive. -/
example : (0 : ℝ) < 2 - 1 :=
  pos_of_integral_eq_zero (q := fun s => s - 1) (t := 2) (by norm_num) (by fun_prop)
    (fun a _ b _ hab => by simpa using hab) (by rw [integral_sub_one]; norm_num)

/-- `exists_pos_integral_eq_zero` for `s ↦ s ^ 2 - 1`, with running integral `t ^ 3 / 3 - t`. -/
example : ∃ t : ℝ, 0 < t ∧ ∫ s in (0 : ℝ)..t, (s ^ 2 - 1) = 0 := by
  have hI : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, (s ^ 2 - 1) = t ^ 3 / 3 - t := fun t => by
    rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 0 t)
      intervalIntegrable_const, integral_pow]
    norm_num
  refine exists_pos_integral_eq_zero (by fun_prop) (by norm_num) ?_
  simp only [hI]
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun t ht => ?_)
    (tendsto_atTop_add_const_right atTop (-3) tendsto_id)
  simp only [id]
  nlinarith [mul_nonneg ht (sq_nonneg (t - 2)), sq_nonneg (t - 5 / 4)]

end MathlibExtTest.RunningIntegralZero
