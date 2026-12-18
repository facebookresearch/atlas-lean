/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Dilog
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiCanonical

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A rational certificate for the constant `ρ`

The constant is `alaeiRho = 1 + R p*`. Here `p* = alaeiThreshold` solves `Q p = 1`
(`Q_alaeiThreshold`) and is the unique solution in `(1, ∞)` (`eq_alaeiThreshold_of_Q`).

For `p > 1`, write `z = p⁻²`; then `Q p = -log(1 - z) - Li₂(z) / 2` and `R p = -p log(1 - z)`.

This file proves `2.7183864 < alaeiRho < 2.7183866` (`alaeiRho_mem`) and
`exp 1 < alaeiRho` (`exp_one_lt_alaeiRho`), so `ρ ≠ e`.

**Method.** For `0 ≤ z < 1` both series have nonnegative terms. We use `70` terms for the lower
bound; the tail after `N` terms is at most `z^(N+1) / ((N+1)^m (1 - z))` (`m = 1` for the logarithm,
`m = 2` for `Li₂`), by comparison with a geometric series. At the two rational points
`p₋ = 1.131566658` and `p₊ = 1.131566660` this gives `Q p₊ < 1 < Q p₋`, every inequality
checked by `norm_num` in exact rational arithmetic. As `Q` is strictly antitone on `(1, ∞)`,
`p₋ < p* < p₊`; as `R` is strictly antitone, `R p₊ < R p* < R p₋`, and the same series bounds
give the two sides of `alaeiRho_mem`. The bound on `e` is Mathlib's `Real.exp_one_lt_d9`.

The statement is about the mathematical definitions `alaeiRho`, `Q` and `R`; no decimal
expansion of `ρ` is defined or assumed.
-/

@[expose] public section

open Finset

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open AnonymousPricingConstant

/-- If `f` has sum `s`, `0 ≤ z < 1`, and `f k ≤ c * z^(k+1)` for all `k ≥ N`, then `s` is at
most the sum of the first `N` terms of `f` plus `c * z^(N+1) / (1 - z)`. -/
private theorem hasSum_le_sum_range_add {f : ℕ → ℝ} {s z c : ℝ} (hf : HasSum f s) (N : ℕ)
    (hz0 : 0 ≤ z) (hz1 : z < 1) (hc : ∀ k, N ≤ k → f k ≤ c * z ^ (k + 1)) :
    s ≤ ∑ k ∈ range N, f k + c * z ^ (N + 1) / (1 - z) := by
  have h1 := (hasSum_nat_add_iff' N).2 hf
  have hg : HasSum (fun n : ℕ => c * z ^ (N + 1) * z ^ n) (c * z ^ (N + 1) * (1 - z)⁻¹) :=
    (hasSum_geometric_of_lt_one hz0 hz1).mul_left _
  have hle := hasSum_le (fun n => by
    calc f (n + N) ≤ c * z ^ (n + N + 1) := hc (n + N) (Nat.le_add_left N n)
      _ = c * z ^ (N + 1) * z ^ n := by ring) h1 hg
  rw [div_eq_mul_inv]
  linarith

section Series

variable {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ)
include hz0 hz1

theorem sum_range_le_neg_log :
    ∑ k ∈ range N, z ^ (k + 1) / ((k : ℝ) + 1) ≤ -Real.log (1 - z) :=
  sum_le_hasSum (range N) (fun _ _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hz0]; exact hz1))

theorem neg_log_le_sum_range_add :
    -Real.log (1 - z) ≤
      ∑ k ∈ range N, z ^ (k + 1) / ((k : ℝ) + 1) + 1 / ((N : ℝ) + 1) * z ^ (N + 1) / (1 - z) := by
  refine hasSum_le_sum_range_add
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hz0]; exact hz1)) N hz0 hz1
    fun k hk => ?_
  have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hk')
    (pow_nonneg hz0 _)

omit N in
private theorem hasSum_li2 :
    HasSum (fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) ^ 2) (Real.li2PowerSeries z) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    Real.hasSum_li2PowerSeries (z := z) (by rw [abs_of_nonneg hz0]; exact hz1)

theorem sum_range_le_dilog :
    ∑ k ∈ range N, z ^ (k + 1) / ((k : ℝ) + 1) ^ 2 ≤ Real.li2PowerSeries z :=
  sum_le_hasSum (range N) (fun _ _ => by positivity) (hasSum_li2 hz0 hz1)

theorem dilog_le_sum_range_add :
    Real.li2PowerSeries z ≤ ∑ k ∈ range N, z ^ (k + 1) / ((k : ℝ) + 1) ^ 2 +
      1 / ((N : ℝ) + 1) ^ 2 * z ^ (N + 1) / (1 - z) := by
  refine hasSum_le_sum_range_add (hasSum_li2 hz0 hz1) N hz0 hz1 fun k hk => ?_
  have hk' : ((N : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    nlinarith [N.cast_nonneg (α := ℝ)]
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hk')
    (pow_nonneg hz0 _)

end Series

/-- Use the same explicit series in the threshold function and the certificate. -/
private theorem Q_eq_series (p : ℝ) :
    Q p = -Real.log (1 - (p ^ 2)⁻¹) - Real.li2PowerSeries ((p ^ 2)⁻¹) / 2 := by
  refine congrArg (fun y : ℝ => -Real.log (1 - (p ^ 2)⁻¹) - y / 2) (tsum_congr fun k : ℕ => ?_)
  simp

/-- The lower rational point `p₋ = 1.131566658`. -/
private theorem one_lt_lo : (1 : ℝ) < 1131566658 / 10 ^ 9 := by norm_num

/-- The upper rational point `p₊ = 1.131566660`. -/
private theorem one_lt_hi : (1 : ℝ) < 1131566660 / 10 ^ 9 := by norm_num

set_option maxRecDepth 100000 in
/-- At the upper rational endpoint, `Q(1.131566660) < 1`. -/
theorem Q_hi_lt_one : Q (1131566660 / 10 ^ 9) < 1 := by
  obtain ⟨hz0, hz1⟩ := inv_sq_mem one_lt_hi
  have hL := neg_log_le_sum_range_add hz0.le hz1 70
  have hD := sum_range_le_dilog hz0.le hz1 70
  have hnum : ∑ k ∈ range 70, (((1131566660 / 10 ^ 9 : ℝ) ^ 2)⁻¹) ^ (k + 1) / ((k : ℝ) + 1) +
      1 / ((70 : ℕ) + 1 : ℝ) * (((1131566660 / 10 ^ 9 : ℝ) ^ 2)⁻¹) ^ (70 + 1) /
        (1 - ((1131566660 / 10 ^ 9 : ℝ) ^ 2)⁻¹) -
      (∑ k ∈ range 70, (((1131566660 / 10 ^ 9 : ℝ) ^ 2)⁻¹) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) / 2
        < 1 := by
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  rw [Q_eq_series]
  linarith

set_option maxRecDepth 100000 in
/-- At the lower rational endpoint, `1 < Q(1.131566658)`. -/
theorem one_lt_Q_lo : 1 < Q (1131566658 / 10 ^ 9) := by
  obtain ⟨hz0, hz1⟩ := inv_sq_mem one_lt_lo
  have hL := sum_range_le_neg_log hz0.le hz1 70
  have hD := dilog_le_sum_range_add hz0.le hz1 70
  have hnum : 1 < ∑ k ∈ range 70, (((1131566658 / 10 ^ 9 : ℝ) ^ 2)⁻¹) ^ (k + 1) / ((k : ℝ) + 1) -
      (∑ k ∈ range 70, (((1131566658 / 10 ^ 9 : ℝ) ^ 2)⁻¹) ^ (k + 1) / ((k : ℝ) + 1) ^ 2 +
        1 / ((70 : ℕ) + 1 : ℝ) ^ 2 * (((1131566658 / 10 ^ 9 : ℝ) ^ 2)⁻¹) ^ (70 + 1) /
          (1 - ((1131566658 / 10 ^ 9 : ℝ) ^ 2)⁻¹)) / 2 := by
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  rw [Q_eq_series]
  linarith

/-- **The threshold is pinned:** `1.131566658 < p* < 1.131566660`. -/
theorem alaeiThreshold_mem :
    1131566658 / 10 ^ 9 < alaeiThreshold ∧ alaeiThreshold < (1131566660 / 10 ^ 9 : ℝ) := by
  have h1 := one_lt_alaeiThreshold
  have hQ := Q_alaeiThreshold
  constructor
  · by_contra h
    have hle : alaeiThreshold ≤ 1131566658 / 10 ^ 9 := not_lt.mp h
    rcases hle.lt_or_eq with hlt | heq
    · have := strictAntiOn_Q (show alaeiThreshold ∈ Set.Ioi (1 : ℝ) from h1)
        (show (1131566658 / 10 ^ 9 : ℝ) ∈ Set.Ioi 1 from one_lt_lo) hlt
      linarith [one_lt_Q_lo]
    · rw [heq] at hQ
      linarith [one_lt_Q_lo]
  · by_contra h
    have hle : (1131566660 / 10 ^ 9 : ℝ) ≤ alaeiThreshold := not_lt.mp h
    rcases hle.lt_or_eq with hlt | heq
    · have := strictAntiOn_Q (show (1131566660 / 10 ^ 9 : ℝ) ∈ Set.Ioi 1 from one_lt_hi)
        (show alaeiThreshold ∈ Set.Ioi (1 : ℝ) from h1) hlt
      linarith [Q_hi_lt_one]
    · rw [← heq] at hQ
      linarith [Q_hi_lt_one]

/-- `ρ = 1 + R p*`. -/
private theorem alaeiRho_eq_R : alaeiRho = 1 + R alaeiThreshold := rfl

set_option maxRecDepth 100000 in
/-- **`2.7183864 < ρ < 2.7183866`.** -/
theorem alaeiRho_mem : (2.7183864 : ℝ) < alaeiRho ∧ alaeiRho < 2.7183866 := by
  obtain ⟨hlo, hhi⟩ := alaeiThreshold_mem
  have h1 := one_lt_alaeiThreshold
  have hRhi := strictAntiOn_R (show alaeiThreshold ∈ Set.Ioi (1 : ℝ) from h1)
    (show (1131566660 / 10 ^ 9 : ℝ) ∈ Set.Ioi 1 from one_lt_hi) hhi
  have hRlo := strictAntiOn_R (show (1131566658 / 10 ^ 9 : ℝ) ∈ Set.Ioi 1 from one_lt_lo)
    (show alaeiThreshold ∈ Set.Ioi (1 : ℝ) from h1) hlo
  rw [alaeiRho_eq_R]
  constructor
  · obtain ⟨hz0, hz1⟩ := inv_sq_mem one_lt_hi
    have hL := sum_range_le_neg_log hz0.le hz1 70
    have hnum : (2.7183864 : ℝ) < 1 + 1131566660 / 10 ^ 9 *
        ∑ k ∈ range 70, (((1131566660 / 10 ^ 9 : ℝ) ^ 2)⁻¹) ^ (k + 1) / ((k : ℝ) + 1) := by
      simp only [sum_range_succ, sum_range_zero]
      norm_num
    rw [R_eq one_lt_hi] at hRhi
    nlinarith
  · obtain ⟨hz0, hz1⟩ := inv_sq_mem one_lt_lo
    have hL := neg_log_le_sum_range_add hz0.le hz1 70
    have hnum : 1 + 1131566658 / 10 ^ 9 *
        (∑ k ∈ range 70, (((1131566658 / 10 ^ 9 : ℝ) ^ 2)⁻¹) ^ (k + 1) / ((k : ℝ) + 1) +
          1 / ((70 : ℕ) + 1 : ℝ) * (((1131566658 / 10 ^ 9 : ℝ) ^ 2)⁻¹) ^ (70 + 1) /
            (1 - ((1131566658 / 10 ^ 9 : ℝ) ^ 2)⁻¹)) < (2.7183866 : ℝ) := by
      simp only [sum_range_succ, sum_range_zero]
      norm_num
    rw [R_eq one_lt_lo] at hRlo
    nlinarith

/-- `e < 2.7182819`. -/
theorem exp_one_lt : Real.exp 1 < 2.7182819 :=
  Real.exp_one_lt_d9.trans (by norm_num)

/-- **`e < ρ`.** The proof combines `exp_one_lt` and the lower bound in `alaeiRho_mem`:
`e < 2.7182819 < 2.7183864 < ρ`. -/
theorem exp_one_lt_alaeiRho : Real.exp 1 < alaeiRho :=
  exp_one_lt.trans (lt_trans (by norm_num) alaeiRho_mem.1)

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
