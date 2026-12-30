/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Covariance
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis

/-!
# Exponentiating the covariance bound

For `L ≥ 1`, zeta at `1 + 1/L` has norm at most `3L`. This controls the diagonal of the
covariance. The off-diagonal terms give the factors of zeta at the differences of the shifts,
with the arguments and exponents unchanged.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex

variable {m : ℕ} {L : ℝ}

/-- The product over pairs `j < k` of the norms of zeta at real part `1 + 1/L` and imaginary
part `α j - α k`, raised to `2 β j β k`. -/
noncomputable def shiftFactor (β α : Fin m → ℝ) (L : ℝ) : ℝ :=
  ∏ j, ∏ k, if j < k then
    ‖riemannZeta (1 + ((α j - α k : ℝ) : ℂ) * I + ((1 / L : ℝ) : ℂ))‖ ^
      (2 * β j * β k) else 1

/-- For `L ≥ 1`, the zeta norm at `1 + 1/L` is at most `3L`, by
`MetaMathlibExt.norm_riemannZeta_le_of_re_pos` at a positive real argument. -/
theorem diagonal_zeta (hL : 1 ≤ L) :
    ‖riemannZeta (((1 + 1 / L : ℝ) : ℂ))‖ ≤ 3 * L := by
  have hl := zero_lt_one.trans_le hL
  have hp : 0 < 1 / L := by positivity
  have hr : 0 < 1 + 1 / L := by positivity
  have hn : ((1 + 1 / L : ℝ) : ℂ) ≠ 1 := by
    rw [Ne, ofReal_eq_one]
    linarith
  refine (MetaMathlibExt.norm_riemannZeta_le_of_re_pos (by rwa [ofReal_re]) hn).trans ?_
  rw [ofReal_re, norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne',
    ofReal_add, ofReal_one, add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos hp,
    one_div_one_div]
  linarith

/-- For real weights and shifts, any finite variance sum at `1 + 1/L`, with `L ≥ 1`,
exponentiates to at most `(3L)^(∑ β²)` times the product over pairs of zeta factors. -/
theorem exp_sum_variance_le (hL : 1 ≤ L) (β α : Fin m → ℝ) (N : Finset ℕ) :
    Real.exp (∑ n ∈ N, varianceTerm β α (1 + 1 / L) n) ≤
      (3 * L) ^ (∑ j, β j ^ 2) * shiftFactor β α L := by
  have hl := zero_lt_one.trans_le hL
  have hσ : 1 < 1 + 1 / L := lt_add_of_pos_right _ (by positivity)
  have hn (t : ℝ) : 0 < ‖riemannZeta (((1 + 1 / L : ℝ) : ℂ) + t * I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ))
  have hd : 0 < ‖riemannZeta (((1 + 1 / L : ℝ) : ℂ))‖ := by simpa using hn 0
  refine (Real.exp_le_exp.mpr (sum_variance_le hσ β α N)).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul ?_ (le_of_eq ?_) (Real.exp_pos _).le (by positivity)
  · rw [mul_comm, ← Real.rpow_def_of_pos hd]
    exact Real.rpow_le_rpow hd.le (diagonal_zeta hL) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [Real.exp_sum, shiftFactor]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hjk : j < k
    · rw [ite_eq_left hjk, ite_eq_left hjk, mul_comm, ← Real.rpow_def_of_pos (hn _)]
      rw [ofReal_add, ofReal_one, add_right_comm]
    · simp [hjk]

end MathlibExt.NumberTheory.ShiftedZetaMoments
