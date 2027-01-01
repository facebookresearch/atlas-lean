/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine.Truncation
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis

/-!
# Real parts of the Dirichlet series for log zeta and its negative derivative

For `b > 0` and real `t`, the Dirichlet series for `log ζ` and `-ζ′/ζ` at `1 + b + it`
have nonnegative coefficients. The first series gives a lower bound for the norm of zeta
when `b ≤ 1`. For `b ≤ 0.004`, summing `2(1 + cos x)²` against the weights of the second
series bounds a combination of the real parts of `ζ′/ζ` at ordinates `t` and `2t`.
-/

open Real
open ArithmeticFunction hiding log
open Complex (I)

namespace MetaMathlibExt.ZetaTruncation

/-- Real part of a real coefficient times an inverse complex power of a positive integer. -/
private theorem real_term (n : ℕ) (hn : n ≠ 0) (a σ t : ℝ) :
    ((a : ℂ) / (n : ℂ) ^ ((σ : ℂ) + t * I)).re = a / (n : ℝ) ^ σ * cos (t * log n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Complex.cpow_add _ _ (by exact_mod_cast hn : (n : ℂ) ≠ 0), ← Complex.ofReal_natCast n,
    ← Complex.ofReal_cpow hp.le, div_mul_eq_div_div, ← Complex.ofReal_div,
    div_eq_mul_inv (G := ℂ), Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),
    ← Complex.ofReal_log hp.le, ← Complex.exp_neg,
    show -((log n : ℂ) * (t * I)) = (↑(-(t * log n)) : ℂ) * I by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, cos_neg]

private theorem real_series (a : ℕ → ℝ) (h0 : a 0 = 0) (σ t : ℝ)
    (hs : LSeriesSummable (fun n => (a n : ℂ)) (σ + t * I)) :
    HasSum (fun n : ℕ => a n / (n : ℝ) ^ σ * cos (t * log n))
      (LSeries (fun n => (a n : ℂ)) (σ + t * I)).re := by
  refine (Complex.hasSum_re hs.hasSum).congr_fun fun n => ?_
  by_cases hn : n = 0
  · simp [hn, h0]
  rw [LSeries.term_of_ne_zero hn, real_term n hn]

/-- Nonnegative weights in the real series for log zeta at `1 + b + it`. -/
@[expose] public noncomputable def weight (b : ℝ) (n : ℕ) :=
  (vonMangoldt n / log n) / (n : ℝ) ^ (1 + b)

/-- For every real shift `b` and natural number `n`, the weight
`(vonMangoldt n / log n) / n ^ (1 + b)` is nonnegative. -/
public theorem weight_nonneg (b : ℝ) (n : ℕ) : 0 ≤ weight b n :=
  div_nonneg (div_nonneg vonMangoldt_nonneg (log_natCast_nonneg n)) (rpow_nonneg (by positivity) _)

/-- For `b > 0` and real `t`, the cosine series with terms `weight b n * cos (t * log n)`
sums to `log ‖ζ(1 + b + it)‖`. -/
public theorem log_series {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasSum (fun n : ℕ => weight b n * cos (t * log n))
      (log ‖riemannZeta (↑(1 + b : ℝ) + t * I)‖) := by
  let a (n : ℕ) := vonMangoldt n / log n
  have ha : LSeries.abscissaOfAbsConv (fun n => (a n : ℂ)) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => ?_⟩
    unfold a
    rw [Complex.norm_of_nonneg (div_nonneg (vonMangoldt_nonneg (n := n)) (log_natCast_nonneg n))]
    rcases (log_natCast_nonneg n).eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    exact div_le_one_of_le₀ vonMangoldt_le_log h.le
  have hs : 1 < (↑(1 + b : ℝ) + t * I).re := by simpa
  have hh := real_series a (by simp [a]) (1 + b) t
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (ha.trans_lt (by
      rw [← EReal.coe_one, EReal.coe_lt_coe_iff]; exact hs)))
  rw [← riemannZeta_eq_exp_LSeries hs, Complex.norm_exp, Real.log_exp]
  simpa only [a, weight, Complex.ofReal_div] using hh

/-- For `0 < b ≤ 1`, the bound `‖ζ(1 + b)‖ ≤ 1 / b + 3` is a corollary of
`MetaMathlibExt.norm_riemannZeta_le_of_re_pos`. -/
public theorem real_upper {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    ‖riemannZeta (↑(1 + b : ℝ))‖ ≤ 1 / b + 3 := by
  have h : 0 < 1 + b := by linarith
  have hh := norm_riemannZeta_le_of_re_pos (s := ↑(1 + b : ℝ)) h (by
    intro e; have he := congrArg Complex.re e; simp at he; linarith)
  rw [Complex.ofReal_re, Complex.norm_of_nonneg h.le,
    show (↑(1 + b : ℝ) : ℂ) - 1 = ↑b by push_cast; ring, Complex.norm_of_nonneg hb.le] at hh
  have hdiv : (1 + b) / (1 + b) ≤ 1 + b := div_le_self h.le (by linarith)
  linarith

/-- For `1 < Re s ≤ 2`, positivity of the coefficients of log zeta gives
`(Re s - 1) / (1 + 3 * (Re s - 1)) ≤ ‖ζ(s)‖`. -/
public theorem vertical_lower {s : ℂ} (hs : 1 < s.re) (hs' : s.re ≤ 2) :
    (s.re - 1) / (1 + 3 * (s.re - 1)) ≤ ‖riemannZeta s‖ := by
  let b := s.re - 1
  have hb : 0 < b := by unfold b; linarith
  have he : (↑(1 + b : ℝ) : ℂ) + s.im * I = s := by
    rw [show 1 + b = s.re by unfold b; ring, Complex.re_add_im]
  have h := ((log_series hb s.im).add (log_series hb 0)).nonneg fun n => by
    rw [zero_mul, cos_zero, mul_one]
    nlinarith [weight_nonneg b n, neg_one_le_cos (s.im * log n)]
  rw [he, Complex.ofReal_zero, zero_mul, add_zero, ← log_mul
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs))
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa)))] at h
  have h1 : 1 ≤ ‖riemannZeta s‖ * ‖riemannZeta (↑(1 + b : ℝ))‖ := by
    have hpos := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs)
    have hpos' : 0 < ‖riemannZeta (↑(1 + b : ℝ))‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa))
    exact (log_nonneg_iff (by positivity)).mp h
  have hu := h1.trans (mul_le_mul_of_nonneg_left (real_upper hb (by unfold b; linarith))
    (norm_nonneg _))
  change b / (1 + 3 * b) ≤ _
  rw [div_le_iff₀ (by positivity)]
  field_simp at hu
  linarith

private theorem slope_series {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasSum (fun n : ℕ => vonMangoldt n / (n : ℝ) ^ (1 + b) * cos (t * log n))
      (-(deriv riemannZeta (↑(1 + b : ℝ) + t * I) /
        riemannZeta (↑(1 + b : ℝ) + t * I))).re := by
  have hs : 1 < (↑(1 + b : ℝ) + t * I).re := by simpa
  have h := real_series vonMangoldt (by simp) (1 + b) t (LSeriesSummable_vonMangoldt hs)
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div] at h
  exact h

private theorem real_slope {b : ℝ} (hb : 0 < b) (hb' : b ≤ 0.004) :
    b * (-(deriv riemannZeta (↑(1 + b : ℝ)) / riemannZeta (↑(1 + b : ℝ)))).re ≤ 1.001 := by
  let s : ℂ := ↑(1 + b : ℝ)
  have hs : 1 < s.re := by simpa [s]
  have hw : ‖s - 1‖ = b := by
    rw [show s - 1 = ↑b by unfold s; push_cast; ring, Complex.norm_of_nonneg hb.le]
  have hn : ‖s‖ = 1 + b := Complex.norm_of_nonneg (by linarith)
  have hlo := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans (pole hs))
  rw [norm_div, hw, hn, add_div, div_self hb.ne'] at hlo
  have hhi := first hs
  rw [hw, hn] at hhi
  apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb.le).trans
  rw [norm_neg, norm_div, ← mul_div_assoc, div_le_iff₀
    (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs))]
  apply le_of_mul_le_mul_left _ hb
  have h1 : b * (1 / b) = 1 := by field_simp
  have h2 : b ^ 2 * (1 / b ^ 2) = 1 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left hlo hb.le
  have h4 := mul_le_mul_of_nonneg_left hhi (sq_nonneg b)
  change b * (b * ‖deriv riemannZeta s‖) ≤ b * (1.001 * ‖riemannZeta s‖)
  nlinarith [show b ^ 3 ≤ 0.004 ^ 3 by gcongr]

/-- For `0 < b ≤ 0.004`, let `d(u) = ζ′(1 + b + iu) / ζ(1 + b + iu)`. Then for every
real `t`, the three-frequency positivity inequality gives `4b Re d(t) + b Re d(2t) ≤ 3.003`. -/
public theorem slope {b : ℝ} (hb : 0 < b) (hb' : b ≤ 0.004) (t : ℝ) :
    let d (u : ℝ) := deriv riemannZeta (↑(1 + b : ℝ) + u * I) /
      riemannZeta (↑(1 + b : ℝ) + u * I)
    4 * b * (d t).re + b * (d (2 * t)).re ≤ 3.003 := by
  have hh := (((slope_series hb 0).mul_left 3).add
    ((slope_series hb t).mul_left 4)).add (slope_series hb (2 * t))
  have h := hh.nonneg fun n => by
    rw [zero_mul, cos_zero, mul_one, mul_assoc (2 : ℝ), cos_two_mul]
    have hz := mul_nonneg (div_nonneg (vonMangoldt_nonneg (n := n))
      (rpow_nonneg (Nat.cast_nonneg n) (1 + b))) (sq_nonneg (1 + cos (t * log n)))
    linarith
  have h0 := real_slope hb hb'
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.neg_re] at h h0 ⊢
  linarith [mul_le_mul_of_nonneg_left h hb.le]

end MetaMathlibExt.ZetaTruncation
