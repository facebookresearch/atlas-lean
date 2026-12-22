/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds

/-! Tests for the `tanh`/`artanh` bounds: `tanh' 0 = 1` and `tanh' (artanh (1/2)) = 3/4`;
`|tanh x| ≤ |x|` at a negative point; the cubic lower bound at `x = 1`; oddness and the series
bounds of `artanh` at `1/2`, which give `13/12 ≤ log 3 ≤ 4/3`; the bounds for
`artanh x / x` at `x = -1/2`; smoothness of `tanh`; the half-argument formula at `log 3`; the
strict upper bound for `artanh` at `1/2`; and the exponential form, strict monotonicity and the
limits at `±∞` of `tanh`. -/

@[expose] public section

open Real Set

namespace MathlibExtTest.Analysis.SpecialFunctions.ArtanhBounds

/-- **`artanh (1/2)` in closed form.** `artanh (1/2) = (log 3) / 2`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eq. (4.37.24). -/
theorem artanh_half : artanh (1 / 2) = Real.log 3 / 2 := by
  rw [artanh_eq_half_log ⟨by norm_num, by norm_num⟩]
  norm_num
  ring

/-- `tanh' 0 = 1 - tanh 0 ^ 2 = 1`. -/
example : HasDerivAt tanh 1 0 := by
  simpa using hasDerivAt_tanh 0

/-- `tanh' (artanh (1/2)) = 1 - (1/2)² = 3/4`. -/
example : HasDerivAt tanh (3 / 4) (artanh (1 / 2)) := by
  have h := hasDerivAt_tanh (artanh (1 / 2))
  rwa [tanh_artanh ⟨by norm_num, by norm_num⟩, show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num]
    at h

/-- `|tanh (-3)| ≤ 3`. -/
example : |tanh (-3 : ℝ)| ≤ 3 := by
  simpa using abs_tanh_le_abs (-3 : ℝ)

/-- `2/3 ≤ tanh 1`. -/
example : (2 / 3 : ℝ) ≤ tanh 1 := by
  have := sub_pow_three_div_three_le_tanh (x := 1) zero_le_one
  norm_num at this
  linarith

/-- `0 ≤ tanh (1/2)` but the bound is one-sided: `tanh (-1/2) < 0`. -/
example : 0 ≤ tanh (1 / 2 : ℝ) ∧ tanh (-1 / 2 : ℝ) < 0 := by
  refine ⟨tanh_nonneg (by norm_num), ?_⟩
  have h := tanh_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hne : tanh (1 / 2 : ℝ) ≠ 0 := by
    intro h0
    have := congrArg artanh h0
    rw [artanh_tanh, artanh_zero] at this
    norm_num at this
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, tanh_neg]
  have := lt_of_le_of_ne h (Ne.symm hne)
  linarith

/-- `artanh (-1/2) = -(log 3)/2`. -/
example : artanh (-(1 / 2)) = -(Real.log 3 / 2) := by
  rw [artanh_neg_eq_neg_artanh, artanh_half]

/-- The series bounds at `x = 1/2`: `13/24 ≤ artanh (1/2) ≤ 2/3`, i.e. `13/12 ≤ log 3 ≤ 4/3`. -/
example : 13 / 12 ≤ Real.log 3 ∧ Real.log 3 ≤ 4 / 3 := by
  have h1 := add_pow_three_div_three_le_artanh (x := 1 / 2) (by norm_num) (by norm_num)
  have h2 := artanh_le_div_one_sub_sq (x := 1 / 2) (by norm_num) (by norm_num)
  rw [artanh_half] at h1 h2
  constructor <;> norm_num at h1 h2 <;> linarith

/-- At `x = -1/2`: `13/12 ≤ artanh x / x = log 3 ≤ 4/3`. -/
example : 13 / 12 ≤ artanh (-(1 / 2)) / (-(1 / 2)) ∧
    artanh (-(1 / 2)) / (-(1 / 2)) ≤ 4 / 3 := by
  have h1 := one_add_sq_div_three_le_artanh_div (x := -(1 / 2)) (by norm_num) (by norm_num)
  have h2 := artanh_div_le_one_div_one_sub_sq (x := -(1 / 2)) (by norm_num) (by norm_num)
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- `artanh` is continuous at `1/2`. -/
example : ContinuousAt artanh (1 / 2) :=
  continuousOn_artanh.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))

/-- `tanh` is smooth. -/
example : ContDiff ℝ 2 tanh := contDiff_tanh

/-- `artanh x / x → 1` at `0` and `artanh x → ∞` at `1⁻` (used in tests of limits). -/
example : Filter.Tendsto (fun x => artanh x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) ∧
    Filter.Tendsto artanh (nhdsWithin 1 (Iio 1)) Filter.atTop :=
  ⟨tendsto_artanh_div_self, tendsto_artanh_nhdsLT_one⟩

/-- At `x = log 3`, the half-argument formula gives
`tanh (log 3 / 2) = (1 - 1/3) / (1 + 1/3) = 1/2`. -/
example : tanh (Real.log 3 / 2) = 1 / 2 := by
  rw [tanh_half_eq, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The strict upper bound at `1/2`: `artanh (1/2) < (1/2) / (1 - 1/4) = 2/3`. -/
example : artanh (1 / 2) < 2 / 3 := by
  have h := artanh_lt_div_one_sub_sq (x := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

/-- The exponential form at `x = log 3`: `tanh (log 3) = (9 - 1) / (9 + 1) = 4 / 5`. -/
example : tanh (Real.log 3) = 4 / 5 := by
  have h9 : 2 * Real.log 3 = Real.log 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [tanh_eq_one_sub_two_div, h9, Real.exp_log (by norm_num)]
  norm_num

/-- `tanh` is strictly increasing: `tanh (-1) < tanh 0 < tanh 1`. -/
example : tanh (-1 : ℝ) < tanh 0 ∧ tanh (0 : ℝ) < tanh 1 :=
  ⟨strictMono_tanh (by norm_num), strictMono_tanh (by norm_num)⟩

/-- The limits of `tanh` at `±∞`. -/
example : Filter.Tendsto tanh Filter.atTop (nhds 1) ∧
    Filter.Tendsto tanh Filter.atBot (nhds (-1)) :=
  ⟨tendsto_tanh_atTop, tendsto_tanh_atBot⟩

end MathlibExtTest.Analysis.SpecialFunctions.ArtanhBounds
