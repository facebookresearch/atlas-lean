/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChebyshevSignChange.Character
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Cancelling the prime squares in the beta function

For `Re s > 1`, subtracting the Euler logarithm of the principal character modulo four at `2s`
from twice the Euler logarithm of the beta function cancels the even powers. After removing the
linear terms, the remainder is analytic on `Re s > 1/3`.
-/

noncomputable section

namespace MathlibExt.NumberTheory.ChebyshevRace

open Complex DirichletCharacter

private def remLog (z : ℂ) := 2 * -log (1 - z) - -log (1 - z ^ 2) - 2 * z

private lemma remLog_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖remLog z‖ ≤ (3 * (1 - r)⁻¹) * ‖z‖ ^ 3 := by
  have h := hz.trans_lt hr
  have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := pow_le_of_le_one (norm_nonneg _) h.le (by decide)
  have h' := norm_log_sub_logTaylor_le 2 (z := -z) (by simpa)
  have h'' := norm_log_one_add_sub_self_le (z := -(z ^ 2)) (by
    rw [norm_neg, norm_pow]; exact hsq.trans_lt h)
  have ht : logTaylor 3 (-z) = -z - z ^ 2 / 2 := by
    norm_num [logTaylor, Finset.sum_range_succ]
    ring
  have he : remLog z = -2 * (log (1 + -z) - logTaylor 3 (-z)) +
      (log (1 + -(z ^ 2)) - -(z ^ 2)) := by
    rw [ht, remLog, sub_eq_add_neg (1 : ℂ) z, sub_eq_add_neg (1 : ℂ) (z ^ 2)]
    ring
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_neg, norm_ofNat]
  refine (add_le_add (mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 2)) h'').trans ?_
  simp only [norm_neg, norm_pow, Nat.cast_ofNat, Nat.reduceAdd]
  have h1 := inv_anti₀ (by linarith : 0 < 1 - r) (sub_le_sub_left hz 1)
  have h2 := inv_anti₀ (by linarith : 0 < 1 - r) (sub_le_sub_left (hsq.trans hz) 1)
  have h3 : (‖z‖ ^ 2) ^ 2 ≤ ‖z‖ ^ 3 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (norm_nonneg z) h.le (by decide)
  have h4 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg z) 3)
  have h5 := mul_le_mul h3 h2 (by exact inv_nonneg.mpr (by linarith)) (by positivity)
  linarith [show 0 ≤ (1 - r)⁻¹ * ‖z‖ ^ 3 from mul_nonneg
    (inv_nonneg.mpr (by linarith)) (by positivity)]

private lemma remLog_diff {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ remLog z := by
  have slit (w : ℂ) (hw : ‖w‖ < 1) : 1 - w ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    rw [sub_re, one_re]
    exact sub_pos.mpr ((re_le_norm w).trans_lt hw)
  have h2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  exact (((((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).clog
    (slit z hz)).neg.const_mul 2).sub (((differentiableAt_const (1 : ℂ)).sub
      (differentiableAt_id.pow 2)).clog (slit _ h2)).neg).sub (differentiableAt_id.const_mul 2)

private def primeTerm (p : Nat.Primes) (s : ℂ) := chi p * (p : ℂ) ^ (-s)

private lemma primeTerm_bound (p : Nat.Primes) {s : ℂ} {u : ℝ} (hs : u ≤ s.re) :
    ‖primeTerm p s‖ ≤ (p : ℝ) ^ (-u) := by
  rw [primeTerm, norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re]
  exact (mul_le_of_le_one_left (by positivity) (chi.norm_le_one _)).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (neg_le_neg hs))

/-- Sum of the character-weighted inverse prime powers $\chi(p)p^{-s}$. -/
@[expose] public def primeSum (s : ℂ) := ∑' p : Nat.Primes, chi p * (p : ℂ) ^ (-s)

/-- Sum over primes of $-2\log(1-X_p)+\log(1-X_p^2)-2X_p$, where
$X_p=\chi(p)p^{-s}$ and the logarithms are principal. -/
public def eulerRemainder (s : ℂ) := ∑' p : Nat.Primes, remLog (primeTerm p s)

/-- For `Re s > 1`, the terms `chi p * p ^ (-s)` are summable over primes `p`. -/
public lemma primeSum_summable {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => chi p * (p : ℂ) ^ (-s) :=
  (Nat.Primes.summable_rpow.mpr (neg_lt_neg hs)).of_norm_bounded
    (fun p => primeTerm_bound p le_rfl)

/-- The remainder after cancellation of the even powers and removal of the linear terms is
analytic at every complex `s` with `Re s > 1/3`. -/
public lemma eulerRemainder_analytic {s : ℂ} (hs : 1 / 3 < s.re) :
    AnalyticAt ℂ eulerRemainder s := by
  obtain ⟨u, hu, hus⟩ := exists_between hs
  let r := (2 : ℝ) ^ (-u)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpr (p : Nat.Primes) (w : ℂ) (hw : u < w.re) : ‖primeTerm p w‖ ≤ r :=
    (primeTerm_bound p hw.le).trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.prop.two_le) (by linarith))
  have ho : IsOpen {w : ℂ | u < w.re} := isOpen_lt continuous_const continuous_re
  have hsum := (Nat.Primes.summable_rpow.mpr (show -u * (3 : ℕ) < (-1 : ℝ) by
    push_cast; linarith)).mul_left (3 * (1 - r)⁻¹)
  refine (differentiableOn_tsum_of_summable_norm (F := fun p w => remLog (primeTerm p w))
    hsum ?_ ho ?_).analyticOnNhd ho s hus
  · intro p w hw
    have hd : DifferentiableAt ℂ (primeTerm p) w :=
      (differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast p.prop.ne_zero))).const_mul _
    exact ((remLog_diff ((hpr p w hw).trans_lt hr)).comp w hd).differentiableWithinAt
  · intro p w hw
    refine (remLog_bound (hpr p w hw) hr).trans ?_
    rw [Real.rpow_mul_natCast (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (primeTerm_bound p (le_of_lt hw)) _) (mul_nonneg (by norm_num) (inv_nonneg.mpr (by linarith)))

/-- For `Re s > 1`, the square of the Dirichlet beta function at `s` equals the product of
`exp (2 * primeSum s + eulerRemainder s)` and the principal L-function modulo four at `2s`. -/
public theorem beta_square {s : ℂ} (hs : 1 < s.re) :
    exp (2 * primeSum s + eulerRemainder s) * LFunctionTrivChar 4 (2 * s) =
      chi.LFunction s ^ 2 := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  let a (p : Nat.Primes) := -log (1 - primeTerm p s)
  let b (p : Nat.Primes) := -log (1 - (1 : DirichletCharacter ℂ 4) p * (p : ℂ) ^ (-(2 * s)))
  have ha : Summable a := chi.summable_neg_log_one_sub_mul_prime_cpow hs
  have hb : Summable b := (1 : DirichletCharacter ℂ 4).summable_neg_log_one_sub_mul_prime_cpow hs2
  have hp : Summable fun p => primeTerm p s := primeSum_summable hs
  have be (p : Nat.Primes) : b p = -log (1 - primeTerm p s ^ 2) := by
    unfold b primeTerm
    rw [mul_pow, ← chi.pow_apply' two_ne_zero, chi_quadratic.sq_eq_one,
      ← cpow_nat_mul, Nat.cast_ofNat, mul_neg]
  have he : eulerRemainder s = 2 * (∑' p, a p) - (∑' p, b p) - 2 * primeSum s := by
    change _ = _ - _ - 2 * ∑' p, primeTerm p s
    rw [← tsum_mul_left, ← tsum_mul_left, ← (ha.mul_left 2).tsum_sub hb,
      ← ((ha.mul_left 2).sub hb).tsum_sub (hp.mul_left 2)]
    exact tsum_congr fun p => by rw [be]; rfl
  rw [he, add_comm (2 * primeSum s), sub_add_cancel, LFunctionTrivChar,
    LFunction_eq_LSeries _ hs2,
    LFunction_eq_LSeries _ hs, ← LSeries_eulerProduct_exp_log _ hs2,
    ← LSeries_eulerProduct_exp_log _ hs, ← exp_add, ← exp_nat_mul, Nat.cast_ofNat]
  change exp (2 * (∑' p, a p) - (∑' p, b p) + (∑' p, b p)) = exp (2 * ∑' p, a p)
  rw [sub_add_cancel]

end MathlibExt.NumberTheory.ChebyshevRace
