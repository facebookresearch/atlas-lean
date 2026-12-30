/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Truncation

/-!
# Loss from replacing the exponential by a polynomial

For a complex argument of norm at most `K > 0` and truncation before degree `M ≥ 8 K`,
the squared norm of the exponential is bounded by that of the polynomial times
`exp(2 / K)`. The error estimate follows by scaling the absolute series by two.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex Filter Finset

/-- For any complex number and natural truncation index `M`, the norm of the discarded
tail times `2^M` is at most the real exponential at twice the norm of the argument. -/
theorem truncExp_error (z : ℂ) (M : ℕ) :
    ‖exp z - truncExp M z‖ * 2 ^ M ≤ Real.exp (2 * ‖z‖) := by
  have h : HasSum (fun i : ℕ => z ^ i / i.factorial) (exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  apply le_of_tendsto ((h.tendsto_sum_nat.sub_const (truncExp M z)).norm.mul_const (2 ^ M : ℝ))
  filter_upwards [eventually_ge_atTop M] with N hN
  dsimp [truncExp]
  rw [sum_range_sub_sum_range hN]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * ‖z‖) N)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => M ≤ i) _)
    fun _ _ _ => by positivity)
  refine sum_le_sum fun i hi => ?_
  rw [norm_div, norm_pow, norm_natCast, mul_pow, mul_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hi).2) (by positivity)) (by positivity)

/-- If `0 < K`, `‖z‖ ≤ K` and `8K ≤ M`, the squared norm of the exponential is bounded
by `exp(2 / K)` times the squared norm of its truncation before degree `M`. -/
theorem exp_le_truncExp {K : ℝ} {z : ℂ} {M : ℕ} (hK : 0 < K) (hz : ‖z‖ ≤ K)
    (hM : 8 * K ≤ M) :
    Real.exp (2 * z.re) ≤ Real.exp (2 / K) * ‖truncExp M z‖ ^ 2 := by
  have he : ‖exp z - truncExp M z‖ * (K + 1) ≤ ‖exp z‖ := by
    have hlog : 1 / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this
      linarith
    have hpow : Real.exp (4 * K) ≤ (2 : ℝ) ^ M := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg M)]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp K) (norm_nonneg _)) ?_
    apply le_of_mul_le_mul_right _ (Real.exp_pos (4 * K))
    rw [mul_right_comm, norm_exp, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans (truncExp_error z M))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (abs_re_le_norm z)).1]
  have h : ‖exp z‖ ≤ Real.exp (1 / K) * ‖truncExp M z‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / K)) (norm_nonneg _))
    have ha := norm_le_norm_sub_add (exp z) (truncExp M z)
    field_simp
    nlinarith
  rw [norm_exp] at h
  rw [two_mul, Real.exp_add, show 2 / K = 1 / K + 1 / K by ring, Real.exp_add,
    ← sq, ← sq, ← mul_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h 2

end MathlibExt.NumberTheory.ShiftedZetaMoments
