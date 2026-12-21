/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.CentralBinomDigammaSeries
import MathlibExt.Analysis.SpecialFunctions.Gamma.HalfIntegerShifts

/-!
# A shifted central binomial series

The central binomial series is obtained by specializing the complex digamma series to
`h + 1/2`, converting its Gamma factors, and removing the first `h` terms.

## References

* Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of Nörlund*,
  INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343), Corollary 2, identity (20).
-/

namespace MetaMathlibExt

private lemma gamma_nat_half_mul_pow (k : ℕ) :
    Complex.Gamma ((k : ℂ) + 1 / 2) * (4 : ℂ) ^ k =
      (Real.sqrt Real.pi : ℂ) * (k.factorial : ℂ) * (k.centralBinom : ℂ) := by
  have hk : ∀ m : ℕ, (k : ℂ) ≠ -((m : ℂ) + 1) := by
    intro m hm
    have hh := congrArg Complex.re hm
    simp only [Complex.natCast_re, Complex.neg_re, Complex.add_re, Complex.one_re] at hh
    have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hp : (2 : ℂ) ^ (2 * (k : ℂ)) = (4 : ℂ) ^ k := by
    calc
      _ = (2 : ℂ) ^ ((2 * k : ℕ) : ℂ) := by norm_cast
      _ = _ := by rw [Complex.cpow_natCast, pow_mul]; norm_num
  have hg := Gamma_add_half_and_Gamma_half_sub_nat.1 (k : ℂ) hk
  rw [hp, show 2 * (k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial] at hg
  rw [hg, Nat.centralBinom_eq_two_mul_choose, Nat.cast_choose ℂ (by omega : k ≤ 2 * k)]
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hp4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show 2 * k - k = k by omega]
  field_simp

private lemma sin_nat_half (h : ℕ) :
    Complex.sin (Real.pi * ((h : ℂ) + 1 / 2)) = (-1 : ℂ) ^ h := by
  rw [show (Real.pi : ℂ) * ((h : ℂ) + 1 / 2) = (h : ℂ) * Real.pi + Real.pi / 2 by ring,
    Complex.sin_add_pi_div_two, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
  push_cast
  rfl

private lemma digamma_nat_half_gap (h : ℕ) :
    Complex.digamma ((h : ℂ) + 1) - Complex.digamma (1 / 2) =
      ((harmonic h : ℝ) + 2 * Real.log 2 : ℝ) := by
  rw [Complex.digamma_nat_add_one, Complex.digamma_one_half,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

private noncomputable def complexTerm (h n : ℕ) : ℂ :=
  (4 : ℂ) ^ n * (Complex.Gamma ((h : ℂ) + 1 / 2 + 1) *
    Complex.Gamma ((n : ℂ) - ((h : ℂ) + 1 / 2) + 1) / n.factorial) /
      (((n + 1).centralBinom : ℂ) * ((n : ℂ) + 1) ^ 2)

private lemma complexTerm_tail (h n : ℕ) :
    complexTerm h (n + h) =
      (Real.pi : ℂ) / 4 * ((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ) *
        ((n.centralBinom : ℂ) / (((n + h).choose h : ℂ) *
          ((n + h + 1).centralBinom : ℂ) * ((n : ℂ) + h + 1) ^ 2)) := by
  have hg := gamma_nat_half_mul_pow (h + 1)
  have hn := gamma_nat_half_mul_pow n
  have hp : (4 : ℂ) ^ (h + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpn : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← eq_div_iff hp] at hg
  rw [← eq_div_iff hpn] at hn
  have hsq : (Real.sqrt Real.pi : ℂ) ^ 2 = Real.pi := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hf : ((n + h).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + h).factorial_ne_zero
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfh : (h.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  have hc : ((n + h).choose h : ℂ) =
      ((n + h).factorial : ℂ) / ((h.factorial : ℂ) * n.factorial) := by
    rw [Nat.cast_choose ℂ (by omega : h ≤ n + h), Nat.add_sub_cancel_right]
  unfold complexTerm
  rw [show ((h : ℂ) + 1 / 2 + 1) = ((h + 1 : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
    show ((n + h : ℕ) : ℂ) - ((h : ℂ) + 1 / 2) + 1 = (n : ℂ) + 1 / 2 by push_cast; ring,
    hg, hn, hc, Nat.factorial_succ, pow_add, pow_succ]
  push_cast
  field_simp
  rw [hsq]
  ring

private lemma complexTerm_initial (h n : ℕ) (hn : n ≤ h) :
    complexTerm h n =
      (Real.pi : ℂ) / 4 * ((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ) *
        ((-1 : ℂ) ^ (h - n) * (h.choose n : ℂ) /
          (((h - n).centralBinom : ℂ) * ((n + 1).centralBinom : ℂ) * ((n : ℂ) + 1) ^ 2)) := by
  have hg := gamma_nat_half_mul_pow (h + 1)
  have hp : (4 : ℂ) ^ (h + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← eq_div_iff hp] at hg
  have hsq : (Real.sqrt Real.pi : ℂ) ^ 2 = Real.pi := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfh : (h.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  have hfd : ((h - n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (h - n).factorial_ne_zero
  have hd : ((h - n).centralBinom : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero _)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hc : ((n + 1).centralBinom : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero _)
  have hpow : (2 : ℂ) ^ (2 * (h - n)) = (4 : ℂ) ^ (h - n) := by
    rw [pow_mul]; norm_num
  have hprod : (4 : ℂ) ^ n * 4 ^ (h - n) = 4 ^ h := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  unfold complexTerm
  rw [show ((h : ℂ) + 1 / 2 + 1) = ((h + 1 : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
    show (n : ℂ) - ((h : ℂ) + 1 / 2) + 1 = 1 / 2 - ((h - n : ℕ) : ℂ) by
      rw [Nat.cast_sub hn]; ring,
    hg, Gamma_add_half_and_Gamma_half_sub_nat.2 (h - n),
    ← Nat.centralBinom_eq_two_mul_choose, hpow, Nat.cast_choose ℂ hn, Nat.factorial_succ]
  push_cast
  rw [pow_succ]
  field_simp
  rw [hsq]
  linear_combination (h + 1).centralBinom * (Real.pi : ℂ) * hprod

private lemma complexTerm_hasSum (h : ℕ) :
    HasSum (complexTerm h) ((Real.pi : ℂ) / 4 *
      ((-1 : ℂ) ^ h * (((harmonic h : ℝ) + 2 * Real.log 2 : ℝ) : ℂ))) := by
  have hh : ∀ m : ℕ, (h : ℂ) + 1 / 2 ≠ m := by
    intro m hm
    have he : ((2 * h + 1 : ℕ) : ℂ) = ((2 * m : ℕ) : ℂ) := by
      push_cast
      linear_combination 2 * hm
    have he' : 2 * h + 1 = 2 * m := Nat.cast_injective he
    omega
  have hre : -1 / 2 < ((h : ℂ) + 1 / 2).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    norm_num
    have : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
    linarith
  have ht := tsum_four_pow_div_binom_mul_centralBinom_mul_sq hh hre
  change (∑' n, complexTerm h n) = _ at ht
  rw [show (h : ℂ) + 1 / 2 + 1 / 2 = (h : ℂ) + 1 by ring,
    digamma_nat_half_gap, sin_nat_half, div_eq_mul_inv, ← inv_pow, inv_neg, inv_one] at ht
  have hvalue : (Real.pi : ℂ) / 4 *
      ((-1 : ℂ) ^ h * (((harmonic h : ℝ) + 2 * Real.log 2 : ℝ) : ℂ)) ≠ 0 := by
    have hH : 0 ≤ (harmonic h : ℝ) := by
      unfold harmonic
      push_cast
      exact Finset.sum_nonneg fun i _ ↦ by positivity
    have hgap : 0 < (harmonic h : ℝ) + 2 * Real.log 2 := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    apply mul_ne_zero
    · exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
    · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.ofReal_ne_zero.mpr hgap.ne')
  have ht' : (∑' n, complexTerm h n) = (Real.pi : ℂ) / 4 *
      ((-1 : ℂ) ^ h * (((harmonic h : ℝ) + 2 * Real.log 2 : ℝ) : ℂ)) := by
    rw [ht]
    ring
  have hs : Summable (complexTerm h) := by
    by_contra hns
    exact hvalue (ht'.symm.trans (tsum_eq_zero_of_not_summable hns))
  exact ht' ▸ hs.hasSum

/-- **A shifted central binomial series.** For every natural number $h$, with
$H_h = \sum_{j=1}^{h} \frac{1}{j}$ the $h$th harmonic number,
$$\sum_{n=0}^{\infty} \frac{\binom{2n}{n}}{\binom{n+h}{h} \binom{2(n+h+1)}{n+h+1} (n + h + 1)^2} =
\frac{(-1)^h (H_h + 2 \log 2)}{(h + 1) \binom{2(h+1)}{h+1}} -
\sum_{n=0}^{h-1} \frac{(-1)^{h-n} \binom{h}{n}}{\binom{2(h-n)}{h-n} \binom{2(n+1)}{n+1} (n+1)^2}.$$

After replacing $n$ by $n - h$, the left side is
$\sum_{n \ge h} \binom{2(n-h)}{n-h} / \bigl(\binom{n}{h} \binom{2(n+1)}{n+1} (n + 1)^2\bigr)$.

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Corollary 2, identity (20)
(`integers-2025-A18-cor-2`). -/
public theorem tsum_centralBinom_div_choose_mul_centralBinom_mul_sq (h : ℕ) :
    ∑' n : ℕ, (n.centralBinom : ℝ) /
        (((n + h).choose h : ℝ) * ((n + h + 1).centralBinom : ℝ) * ((n : ℝ) + h + 1) ^ 2) =
      (-1) ^ h * ((harmonic h : ℝ) + 2 * Real.log 2) /
          (((h : ℝ) + 1) * ((h + 1).centralBinom : ℝ)) -
        ∑ n ∈ Finset.range h, (-1) ^ (h - n) * (h.choose n : ℝ) /
          (((h - n).centralBinom : ℝ) * ((n + 1).centralBinom : ℝ) * ((n : ℝ) + 1) ^ 2) := by
  have hs := complexTerm_hasSum h
  have hsplit := hs.summable.sum_add_tsum_nat_add h
  have hfinite : (∑ n ∈ Finset.range h, complexTerm h n) =
      ((Real.pi : ℂ) / 4 * ((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ)) *
        ∑ n ∈ Finset.range h, (-1 : ℂ) ^ (h - n) * (h.choose n : ℂ) /
          (((h - n).centralBinom : ℂ) * ((n + 1).centralBinom : ℂ) * ((n : ℂ) + 1) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact complexTerm_initial h n (Finset.mem_range.mp hn).le
  rw [hfinite, hs.tsum_eq] at hsplit
  simp_rw [complexTerm_tail] at hsplit
  rw [tsum_mul_left] at hsplit
  apply Complex.ofReal_injective
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh : (h : ℂ) + 1 ≠ 0 := by exact_mod_cast h.succ_ne_zero
  have hc : ((h + 1).centralBinom : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero _)
  field_simp
  apply mul_left_cancel₀ hp
  push_cast at hsplit
  linear_combination 4 * hsplit

end MetaMathlibExt
