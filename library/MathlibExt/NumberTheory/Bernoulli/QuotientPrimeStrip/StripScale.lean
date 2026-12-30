/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.PrimeWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Choosing the strip scales

Take `L = (log X)²` and round `L^200` up to a natural packet width.
The power constraints hold eventually. Under the scale assumptions,
the sum of weights over the integer strip with its rounded endpoints
differs from `X` by at most `2 X / L²`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real Filter

/-- For all sufficiently large real `X`, `L = (log X)²` and the ceiling
of `L^200` satisfy the strip scale assumptions, by
`isLittleO_log_rpow_rpow_atTop`. -/
theorem eventually_scale :
    ∀ᶠ X : ℝ in atTop, Scale X (log X ^ 2) ⌈(log X ^ 2) ^ 200⌉₊ := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 42, eventually_gt_atTop 0,
    (isLittleO_log_rpow_rpow_atTop ((2 * 201 * 66 : ℕ) : ℝ) zero_lt_one).def zero_lt_one]
    with X hl hx h
  have h₀ : 0 < log X := by linarith
  have h₁ : 1 ≤ log X ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_, Nat.le_ceil _, ?_⟩
  · rw [log_mul hx.ne' (by positivity), log_pow, log_pow]
    norm_num
    nlinarith [log_le_sub_one_of_pos h₀]
  have he : (⌈(log X ^ 2) ^ 200⌉₊ : ℝ) ≤ (log X ^ 2) ^ 201 := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [pow_succ _ 200]
    have hb : 2 ≤ log X ^ 2 := by nlinarith
    have ht := one_le_pow₀ h₁ (n := 200)
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (log X ^ 2) ^ 200)]
  rw [rpow_natCast, rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ log X ^ (2 * 201 * 66)), abs_of_pos hx,
    pow_mul, pow_mul] at h
  exact (pow_le_pow_left₀ (by positivity) he 66).trans h

variable {X L : ℝ} {R : ℕ}

/-- At every admissible scale, `Nat.le_floor` puts the upper
floor at least one above the lower floor. -/
theorem Scale.floor_lt (a : Scale X L R) : ⌊X⌋₊ < ⌊X * L ^ 2⌋₊ := by
  have h := a.low.trans (a.le_width.trans a.width_le)
  have hx : 0 ≤ X := by linarith
  apply Nat.le_floor
  rw [Nat.cast_succ]
  have hL : 2 ≤ L ^ 2 := by nlinarith [a.low]
  linarith [Nat.floor_le hx, mul_le_mul_of_nonneg_left hL hx]

/-- At every admissible scale, the total weight over the integer
strip differs from `X` by at most `2 X / L²`. -/
theorem Scale.total (a : Scale X L R) :
    |(∑ p ∈ window X L, weight X p) - X| ≤ 2 * X / L ^ 2 := by
  have h := a.low.trans (a.le_width.trans a.width_le)
  have hx : 0 < X := by linarith
  have hl : 1 ≤ L := by linarith [a.low]
  have hL : 0 < L := by linarith
  have hm := Nat.lt_floor_add_one X
  have hn := Nat.lt_floor_add_one (X * L ^ 2)
  have h₁ : X ^ 2 / (⌊X⌋₊ + (1 : ℝ)) ≤ X := by
    rw [div_le_iff₀ (by positivity), sq]
    gcongr
  have h₂ : X - 1 ≤ X ^ 2 / (⌊X⌋₊ + (1 : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Nat.floor_le hx.le]
  have h₃ : X ^ 2 / (⌊X * L ^ 2⌋₊ + (1 : ℝ)) ≤ X / L ^ 2 := by
    calc
      _ ≤ X ^ 2 / (X * L ^ 2) := by gcongr
      _ = _ := by field_simp
  have h₄ : 1 ≤ X / L ^ 2 := (one_le_div (by positivity)).2
    ((pow_le_pow_right₀ hl (by decide : 2 ≤ 200)).trans a.power_le)
  have h₅ : 0 ≤ X ^ 2 / (⌊X * L ^ 2⌋₊ + (1 : ℝ)) := by positivity
  rw [window, weight_sum _ a.floor_lt.le, mul_div_assoc, abs_le]
  constructor <;> linarith

end MathlibExt.NumberTheory.QuotientPrimeStrip
