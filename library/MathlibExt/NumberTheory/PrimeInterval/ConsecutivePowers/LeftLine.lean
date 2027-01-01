/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.Digamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithmic derivative of zeta on the line `Re s = -3/2`

For every real `t`, `ζ(-3/2 + i t) ≠ 0` and `‖ζ'/ζ(-3/2 + i t)‖ ≤ log (|t| + 2) + 12`
(`logDeriv_riemannZeta_neg_three_halves_le`).
-/

namespace MetaMathlibExt

open Real

private lemma log_le_three_quarters_sqrt {x : ℝ} (hx : 0 < x) :
    log x ≤ 3 / 4 * √x := by
  have he : 8 / 3 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hp := sqrt_pos.mpr hx
  have h := log_le_sub_one_of_pos (div_pos hp (exp_pos 1))
  rw [log_div hp.ne' (exp_pos _).ne', log_exp, log_sqrt hx.le] at h
  have hq : √x / exp 1 ≤ 3 / 8 * √x := by
    rw [div_le_iff₀ (exp_pos 1)]
    nlinarith [mul_le_mul_of_nonneg_left he hp.le]
  linarith

private lemma mangoldt_five_halves {s : ℂ} (hs : s.re = 5 / 2) (n : ℕ) :
    ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n‖ ≤
      3 / 4 * (if n = 1 then 0 else 1 / (n : ℝ) ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [LSeries.term]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow : (n : ℝ) ^ s.re = √(n : ℝ) * (n : ℝ) ^ 2 := by
    rw [hs, sqrt_eq_rpow, show (5 : ℝ) / 2 = 1 / 2 + (2 : ℕ) by norm_num,
      rpow_add hn0, rpow_natCast]
  rw [LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn1, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hpow]
  calc
    _ ≤ (3 / 4 * √(n : ℝ)) / (√(n : ℝ) * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
        (log_le_three_quarters_sqrt hn0)) (by positivity)
    _ = _ := by field_simp

private lemma logDeriv_five_halves {s : ℂ} (hs : s.re = 5 / 2) :
    ‖logDeriv riemannZeta s‖ ≤ 1 / 2 := by
  have hs1 : 1 < s.re := by linarith
  have hh := ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  let f (n : ℕ) := if n = 1 then 0 else 1 / (n : ℝ) ^ 2
  have hf : Summable f := by
    refine hasSum_zeta_two.summable.congr_cofinite ?_
    filter_upwards [Set.finite_singleton (1 : ℕ) |>.compl_mem_cofinite] with n hn
    simp [f, show n ≠ 1 by simpa using hn]
  have ht : ∑' n, f n ≤ 2 / 3 := by
    have h := hasSum_zeta_two.summable.tsum_eq_add_tsum_ite 1
    rw [hasSum_zeta_two.tsum_eq, Nat.cast_one, one_pow, div_one] at h
    unfold f
    nlinarith [pi_lt_d2, pi_pos]
  rw [logDeriv_apply, ← norm_neg, ← neg_div,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1, LSeries]
  unfold LSeriesSummable at hh
  refine (norm_tsum_le_tsum_norm hh.norm).trans ?_
  refine (hh.norm.tsum_le_tsum (mangoldt_five_halves hs) (hf.mul_left (3 / 4))).trans ?_
  rw [hf.tsum_mul_left]
  linarith

open scoped ComplexConjugate in
private lemma norm_tan_left (t : ℝ) :
    ‖Complex.tan (π * (-3 / 2 + t * Complex.I) / 2)‖ ≤ 1 := by
  let z : ℂ := π * (-3 / 2 + t * Complex.I) / 2
  have hc : conj z = -(z - π / 2 + 2 * π) := by
    unfold z
    simp only [map_div₀, map_add, map_mul, map_neg, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have he : ‖Complex.sin z‖ = ‖Complex.cos z‖ := by
    rw [← Complex.norm_conj (Complex.cos z), ← Complex.cos_conj, hc, Complex.cos_neg,
      Complex.cos_add_two_pi, Complex.cos_sub_pi_div_two]
  change ‖Complex.tan z‖ ≤ 1
  rw [Complex.tan_eq_sin_div_cos, norm_div, he]
  exact div_self_le_one _

private lemma norm_log_two_pi : ‖Complex.log (2 * (π : ℂ))‖ ≤ 1.85 := by
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  rw [show 2 * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity), Complex.norm_real, norm_of_nonneg (log_nonneg hπ)]
  have h := log_le_sub_one_of_pos (show 0 < π / 3 by positivity)
  rw [log_div pi_pos.ne' (by norm_num)] at h
  rw [log_mul (by norm_num) pi_pos.ne']
  linarith only [log_two_lt_d9, log_three_lt_d9, h, pi_lt_d2]

/-- The Riemann zeta function is nonzero at `s = -3/2 + it`, and the norm of
its logarithmic derivative there is at most `log (|t| + 2) + 12`. -/
public theorem logDeriv_riemannZeta_neg_three_halves_le (t : ℝ) :
    riemannZeta (-3 / 2 + t * Complex.I) ≠ 0 ∧
      ‖deriv riemannZeta (-3 / 2 + t * Complex.I) / riemannZeta (-3 / 2 + t * Complex.I)‖ ≤
        Real.log (|t| + 2) + 12 := by
  let s : ℂ := -3 / 2 + t * Complex.I
  have hr : s.re = -3 / 2 := by simp [s]
  have hs (n : ℤ) : s ≠ n := by
    intro h
    rw [h, Complex.intCast_re] at hr
    have hn : (n : ℝ) ≤ -2 ∨ -1 ≤ (n : ℝ) := by
      exact_mod_cast (show n ≤ -2 ∨ -1 ≤ n by omega)
    rcases hn with h | h <;> linarith
  have hr' : (1 - s).re = 5 / 2 := by rw [Complex.sub_re, Complex.one_re, hr]; ring
  have hz : riemannZeta s ≠ 0 := by
    intro he
    apply riemannZeta_ne_zero_of_one_le_re (show 1 ≤ (1 - s).re by linarith)
    rw [riemannZeta_one_sub (fun n h => hs (-n) (by simpa using h))
      (by exact_mod_cast hs 1), he, mul_zero]
  refine ⟨hz, ?_⟩
  change ‖logDeriv riemannZeta s‖ ≤ _
  rw [logDeriv_riemannZeta_one_sub hs hz]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  rw [norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg pi_pos.le,
    Complex.norm_two]
  have ht : ‖Complex.tan (π * s / 2)‖ ≤ 1 := norm_tan_left t
  have hd : ‖Complex.digamma s‖ ≤ log (|t| + 2) + 8 := norm_digamma_neg_three_halves t
  linarith only [norm_log_two_pi, logDeriv_five_halves hr', hd, pi_lt_d2,
    mul_le_mul_of_nonneg_left ht pi_pos.le]

end MetaMathlibExt
