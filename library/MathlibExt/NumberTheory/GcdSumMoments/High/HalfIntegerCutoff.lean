/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Analysis.PerronKernel

/-!
# Perron's formula at a half-integer

For natural numbers `k,N`, suppose the complex coefficients satisfy `|aₙ| ≤ n^k` for every
`n ≥ 1`. At `w = N + 1/2 ≥ 1`, integrating on the line `c = k + 2` up to height
`T ≥ w^(k+4)` gives an error bounded uniformly in the cutoff by four times the sum of
the reciprocal squares of the positive integers.
-/

namespace MetaMathlibExt

open Real MeasureTheory Finset PerronKernel
open Complex (I)

private lemma log_gap {w n : ℝ} (hw : 1 ≤ w) (hn : 0 < n) (hd : 1 / 2 ≤ |w - n|) :
    1 / (4 * w) ≤ |log (w / n)| := by
  have hp : 0 < w := by linarith
  rcases le_total n w with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
    apply le_trans _ (le_abs_self _)
    rw [log_div hp.ne' hn.ne']
    have ha := log_le_sub_one_of_pos (div_pos hn hp)
    rw [log_div hn.ne' hp.ne'] at ha
    apply le_trans _ (show 1 - n / w ≤ _ from by linarith)
    field_simp
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hd
    apply le_trans _ (neg_le_abs _)
    apply le_trans _ (show 1 - w / n ≤ -log (w / n) from by
      linarith [log_le_sub_one_of_pos (div_pos hp hn)])
    field_simp
    nlinarith

private lemma coefficient_le {w n a : ℝ} {k : ℕ} (hw : 0 < w) (hn : 0 < n)
    (ha : a ≤ n ^ k) : a * (w / n) ^ (k + 2) ≤ w ^ (k + 2) * (1 / n ^ 2) := by
  calc
    _ ≤ n ^ k * (w / n) ^ (k + 2) := by gcongr
    _ = _ := by rw [div_pow, pow_add n k 2]; field_simp

private lemma cutoff_term {w T : ℝ} {k N n : ℕ} {a : ℂ} (hw : 1 ≤ w)
    (hw' : w = N + 1 / 2) (hT : w ^ (k + 4) ≤ T) (hn : n ≠ 0) (ha : ‖a‖ ≤ (n : ℝ) ^ k) :
    ‖a * perronKernel (w / n) (k + 2 : ℕ) T - (if n ∈ Icc 1 N then a else 0)‖ ≤
      4 * (1 / (n : ℝ) ^ 2) := by
  have hp : 0 < w := by linarith
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hn' : 0 < (n : ℝ) := by positivity
  have hy := div_pos hp hn'
  have hd : 1 / 2 ≤ |w - n| := by
    rcases le_or_gt n N with h | h
    · exact le_trans (by linarith [show (n : ℝ) ≤ N by exact_mod_cast h]) (le_abs_self _)
    · exact le_trans (by linarith [show (N : ℝ) + 1 ≤ n by exact_mod_cast h]) (neg_le_abs _)
  have hl := log_gap hw hn' hd
  have hlp : 0 < |log (w / n)| := lt_of_lt_of_le (by positivity) hl
  have hy' : w / n ≠ 1 := fun h => by simp [h] at hlp
  have hi : 1 < w / n ↔ n ∈ Icc 1 N := by
    rw [one_lt_div hn', mem_Icc, and_iff_right (by omega : 1 ≤ n)]
    constructor
    · intro h
      by_contra! h'
      linarith [show (N : ℝ) + 1 ≤ n by exact_mod_cast h']
    · intro h
      linarith [show (n : ℝ) ≤ N by exact_mod_cast h]
  have hu := mul_le_mul hT hl (by positivity) ht.le
  have he : w ^ (k + 4) * (1 / (4 * w)) = w ^ (k + 3) / 4 := by
    rw [pow_succ w (k + 3)]
    field_simp
  rw [he] at hu
  have hu' : w ^ (k + 2) ≤ 4 * (T * |log (w / n)|) := by
    linarith [pow_le_pow_right₀ hw (show k + 2 ≤ k + 3 by omega)]
  simp only [← hi]
  rw [show (if 1 < w / n then a else 0) = a * (if 1 < w / n then 1 else 0) by
    split <;> simp, ← mul_sub, norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (perron_bound hy hy' (by positivity) ht)
    (norm_nonneg a))
  rw [← rpow_def_of_pos hy, rpow_natCast]
  calc
    _ ≤ ‖a‖ * ((w / n) ^ (k + 2) / |log (w / n)| / T) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg a)
      exact div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ = ‖a‖ * (w / n) ^ (k + 2) / (T * |log (w / n)|) := by ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      exact (coefficient_le hp hn' ha).trans <| by
        rw [mul_right_comm (4 : ℝ)]
        gcongr

/-- **Perron's formula at a half-integer.** Suppose $k,N$ are natural numbers and the complex
coefficients satisfy $|a_n|\le n^k$ for $n\ge1$. Put $w=N+1/2\ge1$, $c=k+2$ and take
$T\ge w^{k+4}$. For $F(s)=\sum_{n\ge1}a_n n^{-s}$, the integral of
$w^{c+it}F(c+it)/(c+it)$ over $-T\le t\le T$, divided by $2\pi$, differs from
$\sum_{1\le n\le N}a_n$ by at most $4\sum_{n\ge1}n^{-2}$ in modulus. -/
public theorem norm_perron_sub_sum_le {a : ℕ → ℂ} {k N : ℕ} (ha : ∀ n : ℕ, n ≠ 0 →
    ‖a n‖ ≤ (n : ℝ) ^ k) {w T c : ℝ} (hw : 1 ≤ w) (hw' : w = N + 1 / 2)
    (hc : c = (k : ℝ) + 2) (hT : w ^ (k + 4) ≤ T) :
    ‖1 / (2 * (π : ℂ)) * (∫ t in -T..T,
        (w : ℂ) ^ ((c : ℂ) + t * I) * LSeries a (c + t * I) / (c + t * I)) -
      ∑ n ∈ Icc 1 N, a n‖ ≤ 4 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  have hp : 0 < w := by linarith
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have ht' : -T ≤ T := by linarith
  have hc' : 1 ≤ c := by rw [hc]; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have hc₀ : c ≠ 0 := by linarith
  have hc₂ : c = ((k + 2 : ℕ) : ℝ) := by push_cast; exact hc
  let F := fun (n : ℕ) (t : ℝ) => (w : ℂ) ^ ((c : ℂ) + t * I) *
    LSeries.term a (c + t * I) n / (c + t * I)
  have hzero : F 0 = 0 := by ext; simp [F]
  have hF (n : ℕ) (hn : n ≠ 0) :
      F n = fun t : ℝ => a n * ((↑(w / n) : ℂ) ^ ((c : ℂ) + t * I) / (c + t * I)) := by
    ext t
    dsimp only [F]
    rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg hp.le (by positivity), Complex.ofReal_natCast]
    ring
  have hcont (n : ℕ) : Continuous (F n) := by
    by_cases hn : n = 0
    · rw [hn, hzero]
      exact continuous_zero
    rw [hF n hn]
    exact continuous_const.mul (continuous_perronKernel_integrand (by positivity) hc₀)
  have hs := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)
  have hsum : Summable fun n => ∫ t in Set.Ioc (-T) T, ‖F n t‖ := by
    refine .of_norm_bounded (hs.mul_left (w ^ (k + 2) * |T - -T|)) fun n => ?_
    rw [← intervalIntegral.integral_of_le ht', mul_right_comm]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hn : n = 0
    · simp [hn, hzero]
    have hy : 0 < w / n := by positivity
    rw [hF n hn, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hr : ((c : ℂ) + t * I).re = c := by simp
    have hden : 1 ≤ ‖(c : ℂ) + t * I‖ :=
      le_trans (by rwa [hr]) (Complex.re_le_norm ((c : ℂ) + t * I))
    rw [hr, show (w / n) ^ c = (w / n) ^ (k + 2) by rw [hc₂, rpow_natCast]]
    exact (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hden) (norm_nonneg _)).trans
      (coefficient_le hp (by positivity) (ha n hn))
  have h := (hasSum_integral_of_summable_integral_norm
    (fun n => (hcont n).integrableOn_Ioc) hsum).mul_left (1 / (2 * (π : ℂ)))
  have he (t : ℝ) : ∑' n, F n t =
      (w : ℂ) ^ ((c : ℂ) + t * I) * LSeries a (c + t * I) / (c + t * I) := by
    simp only [F, LSeries, div_eq_mul_inv, tsum_mul_right, tsum_mul_left]
  simp_rw [he] at h
  let b := fun n => if n ∈ Icc 1 N then a n else 0
  have hb : HasSum b (∑ n ∈ Icc 1 N, a n) := by
    have h' : HasSum b (∑ n ∈ Icc 1 N, b n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
    rwa [sum_congr (s₂ := Icc 1 N) (g := a) rfl
      fun n hn => show b n = a n from ite_eq_left hn] at h'
  rw [intervalIntegral.integral_of_le ht']
  refine (h.sub hb).norm_le_of_bounded (hs.hasSum.mul_left 4) fun n => ?_
  by_cases hn : n = 0
  · simp [hn, hzero, b]
  rw [← intervalIntegral.integral_of_le ht', hF n hn, intervalIntegral.integral_const_mul,
    mul_left_comm, hc₂]
  exact cutoff_term hw hw' hT hn (ha n hn)

end MetaMathlibExt
