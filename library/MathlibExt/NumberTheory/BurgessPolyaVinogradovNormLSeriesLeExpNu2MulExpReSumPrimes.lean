/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.Analysis.SpecialFunctions.DickmanDeBruijn
public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv
public import MathlibExt.NumberTheory.PrimeCounting.PrimeZetaTailBound
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# A Dirichlet series bound from its prime sum

* `MetaMathlibExt.norm_LSeries_le_exp_nu₂_mul_exp_re_sum_primes`
-/

open Real

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Finset

private noncomputable def logRemainder (x : ℝ) : ℝ :=
  -log (1 - x) - x

private lemma hasSum_logRemainder {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    HasSum (fun k : ℕ ↦ x ^ (k + 2) / (k + 2 : ℝ)) (logRemainder x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hx₀] : |x| < 1)
  simpa [logRemainder, add_assoc, one_add_one_eq_two] using (hasSum_nat_add_iff' 1).2 h

private lemma logRemainder_nonneg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    0 ≤ logRemainder x :=
  (hasSum_logRemainder hx₀ hx₁).tsum_eq ▸ tsum_nonneg (fun _ ↦ by positivity)

-- After truncation, bound the remaining coefficients by the first omitted coefficient.
private lemma logRemainder_le_sum {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (m : ℕ) :
    logRemainder x ≤ (∑ k ∈ range m, x ^ (k + 2) / (k + 2 : ℝ)) +
      x ^ (m + 2) / ((m + 2 : ℝ) * (1 - x)) := by
  have h := (hasSum_nat_add_iff' m).2 (hasSum_logRemainder hx₀ hx₁)
  have hgeom := (hasSum_geometric_of_lt_one hx₀ hx₁).mul_left (x ^ (m + 2) / (m + 2 : ℝ))
  have hle := hasSum_le (fun k ↦ by
    rw [show k + m + 2 = m + 2 + k by omega, pow_add]
    have hden : (m + 2 : ℝ) ≤ (↑(k + m) + 2 : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ x ^ (m + 2) * x ^ k / (m + 2 : ℝ) := by gcongr
      _ = _ := by ring) h hgeom
  rw [← div_eq_mul_inv, div_div] at hle
  linarith

private lemma recip_lt_one {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) / n < 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply (div_lt_iff₀ (by positivity)).2
  linarith

private lemma logRemainder_recip_le {n : ℕ} (hn : 2 ≤ n) :
    logRemainder (1 / (n : ℝ)) ≤ 1 / (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
  have h := logRemainder_le_sum (by positivity) (recip_lt_one hn) 0
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [sum_range_zero, zero_add, Nat.cast_zero] at h
  refine h.trans_eq ?_
  field_simp

private noncomputable def primeRemainder (n : ℕ) : ℝ :=
  if n.Prime then logRemainder (1 / (n : ℝ)) else 0

private lemma primeRemainder_nonneg (n : ℕ) : 0 ≤ primeRemainder n := by
  unfold primeRemainder
  split_ifs with hp
  · exact logRemainder_nonneg (by positivity) (recip_lt_one hp.two_le)
  · exact le_rfl

private lemma summable_primeRemainder : Summable primeRemainder := by
  refine (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).of_nonneg_of_le
    primeRemainder_nonneg fun n ↦ ?_
  unfold primeRemainder
  split_ifs with hp
  · refine (logRemainder_recip_le hp.two_le).trans ?_
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have h := mul_nonneg (show (0 : ℝ) ≤ n by positivity) (show 0 ≤ (n : ℝ) - 2 by linarith)
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · positivity

private lemma summable_logRemainder : Summable (fun p : Nat.Primes ↦
    logRemainder (1 / (p : ℝ))) := by
  refine (summable_primeRemainder.subtype Nat.Prime).congr fun p ↦ ?_
  simp [Function.comp_apply, primeRemainder, p.prop]

-- Round each rational Taylor bound upward on a grid of spacing 10⁻⁹.
private def roundedRecip (d : ℕ) : ℕ :=
  1000000000 / d + 1

private lemma recip_le_roundedRecip {d : ℕ} (hd : 0 < d) :
    (1 : ℝ) / d ≤ (roundedRecip d : ℝ) / 1000000000 := by
  have h : (1000000000 : ℝ) < (d : ℝ) * roundedRecip d := by
    exact_mod_cast Nat.lt_mul_div_succ 1000000000 hd
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by norm_num)]
  linarith

private def roundedRemainder (n : ℕ) : ℕ :=
  (∑ k ∈ range 10, roundedRecip ((k + 2) * n ^ (k + 2))) +
    roundedRecip (12 * n ^ 11 * (n - 1))

private lemma logRemainder_le_rounded {n : ℕ} (hn : 2 ≤ n) :
    logRemainder (1 / (n : ℝ)) ≤ (roundedRemainder n : ℝ) / 1000000000 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine (logRemainder_le_sum (by positivity) (recip_lt_one hn) 10).trans ?_
  rw [roundedRemainder, Nat.cast_add, Nat.cast_sum, add_div, sum_div]
  refine add_le_add (sum_le_sum fun k _ ↦ ?_) ?_
  · convert recip_le_roundedRecip (d := (k + 2) * n ^ (k + 2))
        (Nat.mul_pos (by omega) (pow_pos (by omega) _)) using 1
    push_cast
    rw [one_div_pow, div_mul_eq_div_div_swap]
  · convert recip_le_roundedRecip (d := 12 * n ^ 11 * (n - 1))
        (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by omega) _)) (by omega)) using 1
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    field_simp
    ring

-- Omit integers below two and integers with a displayed proper divisor.
private def hasSmallDivisor (n : ℕ) : Bool :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).any
    (fun d ↦ decide (2 ≤ d ∧ d < n ∧ n % d = 0))

private def roundedPrimeRemainder (n : ℕ) : ℕ :=
  if n < 2 || hasSmallDivisor n then 0 else roundedRemainder n

private lemma roundedPrimeRemainder_of_prime {n : ℕ} (hp : n.Prime) :
    roundedPrimeRemainder n = roundedRemainder n := by
  have hd : hasSmallDivisor n = false := by
    unfold hasSmallDivisor
    rw [List.any_eq_false]
    intro d _ h
    obtain ⟨hd₂, hdn, hmod⟩ := of_decide_eq_true h
    exact hdn.ne ((Nat.dvd_prime_two_le hp hd₂).mp (Nat.dvd_of_mod_eq_zero hmod))
  simp [roundedPrimeRemainder, hp.two_le.not_gt, hd]

-- Bounds in units of 1000 for consecutive blocks of 64 integers starting at zero.
private def blockBound (j : ℕ) : ℕ :=
  [314231, 833, 246, 115, 75, 40, 29, 25,
    14, 14, 13, 9, 8, 7, 5, 6,
    5, 4, 3, 4, 4, 2, 3, 3,
    2, 2, 2, 2, 1, 2, 1, 2][j]?.getD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Check 32 separate closed arithmetic bounds in one declaration.
private lemma block_le (j : ℕ) (hj : j < 32) :
    (∑ i ∈ range 64, roundedPrimeRemainder (j * 64 + i)) ≤ 1000 * blockBound j := by
  interval_cases j <;> decide

private lemma rounded_prime_sum_le :
    (∑ n ∈ range 2049, roundedPrimeRemainder n) ≤ 315750000 := by
  have hblock (m : ℕ) : (∑ n ∈ range (m * 64), roundedPrimeRemainder n) =
      ∑ j ∈ range m, ∑ i ∈ range 64, roundedPrimeRemainder (j * 64 + i) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, Nat.succ_mul, sum_range_add, ih]
  rw [show 2049 = 32 * 64 + 1 by decide, sum_range_succ, hblock]
  have hlast : roundedPrimeRemainder (32 * 64) = 0 := by decide
  rw [hlast, add_zero]
  exact (sum_le_sum fun j hj ↦ block_le j (mem_range.mp hj)).trans (by decide)

private lemma primeRemainder_sum_le :
    (∑ n ∈ range 2049, primeRemainder n) ≤ 0.31575 := by
  calc
    _ ≤ ∑ n ∈ range 2049, (roundedPrimeRemainder n : ℝ) /
        1000000000 := by
      refine sum_le_sum fun n _ ↦ ?_
      by_cases hp : n.Prime
      · simpa [primeRemainder, hp, roundedPrimeRemainder_of_prime hp] using
          logRemainder_le_rounded hp.two_le
      · simp only [primeRemainder, hp, ite_false]
        positivity
    _ ≤ _ := by
      rw [← sum_div, ← Nat.cast_sum]
      have h : (↑(∑ n ∈ range 2049, roundedPrimeRemainder n) : ℝ) ≤ 315750000 := by
        exact_mod_cast rounded_prime_sum_le
      linarith

private lemma primeRemainder_tail_le :
    (∑' k : ℕ, primeRemainder (k + 2049)) ≤ 1 / 4096 := by
  let b (k : ℕ) : ℝ := 1 / (2 * ((k : ℝ) + 2048))
  have hb (k : ℕ) : primeRemainder (k + 2049) ≤ b k - b (k + 1) := by
    have heq : b k - b (k + 1) =
        1 / (2 * (↑(k + 2049) : ℝ) * ((↑(k + 2049) : ℝ) - 1)) := by
      dsimp [b]
      push_cast
      rw [show (k : ℝ) + 1 + 2048 = (k : ℝ) + 2049 by ring,
        show (k : ℝ) + 2049 - 1 = (k : ℝ) + 2048 by ring]
      field_simp
      ring
    rw [heq]
    unfold primeRemainder
    split_ifs with hp
    · exact logRemainder_recip_le hp.two_le
    · push_cast
      have : 0 ≤ (k : ℝ) + 2049 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      positivity
  refine Real.tsum_le_of_sum_range_le (fun k ↦ primeRemainder_nonneg _) fun m ↦ ?_
  calc
    _ ≤ ∑ k ∈ range m, (b k - b (k + 1)) := sum_le_sum fun k _ ↦ hb k
    _ = -(∑ k ∈ range m, (b (k + 1) - b k)) := by
      rw [← sum_neg_distrib]
      simp only [neg_sub]
    _ = b 0 - b m := by rw [sum_range_sub, neg_sub]
    _ ≤ 1 / 4096 := by
      have hb₀ : b 0 = (1 : ℝ) / 4096 := by norm_num [b]
      rw [← hb₀]
      exact sub_le_self _ (by dsimp [b]; positivity)

private lemma tsum_logRemainder_le :
    (∑' p : Nat.Primes, logRemainder (1 / (p : ℝ))) ≤ 0.316 := by
  have heq : (∑' p : Nat.Primes, logRemainder (1 / (p : ℝ))) = ∑' n, primeRemainder n := by
    calc
      _ = ∑' n : ℕ, {n : ℕ | n.Prime}.indicator
          (fun k : ℕ ↦ logRemainder (1 / (k : ℝ))) n :=
        tsum_subtype {n : ℕ | n.Prime} (fun n : ℕ ↦ logRemainder (1 / (n : ℝ)))
      _ = _ := tsum_congr fun n ↦ by simp [primeRemainder, Set.indicator]
  rw [heq, ← summable_primeRemainder.sum_add_tsum_nat_add 2049]
  linarith [primeRemainder_sum_le, primeRemainder_tail_le]

private lemma neg_log_re_le {z : ℂ} {x : ℝ} (hz : ‖z‖ ≤ x) (hx : x < 1) :
    (-Complex.log (1 - z)).re ≤ logRemainder x + z.re := by
  have h₁ := (hasSum_nat_add_iff' 1).2
    (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' (hz.trans_lt hx)))
  have h₂ := hasSum_logRemainder ((norm_nonneg z).trans hz) hx
  have h := hasSum_le (fun k ↦ by
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (k : ℂ) + 1 + 1 = ((k + 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    gcongr
    calc
      (z ^ (k + 1 + 1)).re ≤ ‖z ^ (k + 1 + 1)‖ := Complex.re_le_norm _
      _ ≤ x ^ (k + 2) := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz _) h₁ h₂
  simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at h
  linarith

private lemma norm_LSeries_le_prime_sum
    {g : ArithmeticFunction ℂ} (hg₁ : g 1 = 1) (hmul : g.IsCompletelyMultiplicative)
    (hg : ∀ n, ‖g n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (⇑g) s‖ ≤ exp (∑' p : Nat.Primes, logRemainder (1 / (p : ℝ))) *
      exp (∑' p : Nat.Primes, g p / (p : ℂ) ^ s).re := by
  let f : ℕ →*₀ ℂ :=
    { toFun := LSeries.term (⇑g) s
      map_zero' := LSeries.term_zero _ _
      map_one' := by rw [LSeries.term_of_ne_zero one_ne_zero, hg₁]; simp
      map_mul' := by
        intro m n
        rcases eq_or_ne m 0 with rfl | hm
        · simp
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
          LSeries.term_of_ne_zero hn, hmul m n, Nat.cast_mul,
          Complex.natCast_mul_natCast_cpow, mul_div_mul_comm] }
  have hsum : Summable (fun n ↦ ‖f n‖) := by
    refine (LSeriesSummable_one_iff.mpr hs).norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    intro n
    exact LSeries.norm_term_le s (by simpa using hg n : ‖g n‖ ≤ ‖(1 : ℕ → ℂ) n‖)
  let a (p : Nat.Primes) : ℂ := g p / (p : ℂ) ^ s
  have hfa (p : Nat.Primes) : f p = a p := LSeries.term_of_ne_zero p.prop.ne_zero _ _
  have ha : Summable a := (hsum.of_norm.subtype Nat.Prime).congr hfa
  have hlog := Complex.hasSum_re ha.clog_one_sub.neg.hasSum
  have hbound (p : Nat.Primes) : ‖a p‖ ≤ 1 / (p : ℝ) := by
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
    have hpow : (p : ℝ) ≤ (p : ℝ) ^ s.re := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp hs.le
    change ‖g p / (p : ℂ) ^ s‖ ≤ _
    rw [norm_div, Complex.norm_natCast_cpow_of_pos p.prop.pos]
    exact (div_le_div_of_nonneg_right (hg p) (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) hpow)
  have heq : Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - a p)) =
      LSeries (⇑g) s := by
    calc
      _ = ∑' n : ℕ, f n := by
        simpa only [hfa] using EulerProduct.exp_tsum_primes_log_eq_tsum hsum
      _ = _ := by rw [LSeries]; exact tsum_congr fun _ ↦ rfl
  rw [← heq, Complex.norm_exp, ← exp_add]
  apply exp_le_exp.mpr
  have h := hasSum_le (fun p ↦ neg_log_re_le (hbound p) (recip_lt_one p.prop.two_le))
    hlog (summable_logRemainder.hasSum.add (Complex.hasSum_re ha.hasSum))
  simpa [a] using h

end Helpers

/-- **Bound for a Dirichlet series by its prime sum.** Let $g$ be a complex-valued completely
multiplicative arithmetic function with $g(1) = 1$ and $|g(n)| \le 1$ for every $n$, and let
$F(s) = \sum_{n \ge 1} g(n) n^{-s}$ be its Dirichlet series. Let
$\nu_2 = \sum_p (-\log(1 - 1/p) - 1/p)$, summed over all primes $p$. Then $\nu_2 \le 0.316$, and
for every complex $s$ with $\operatorname{Re} s > 1$,
$|F(s)| \le e^{\nu_2} \exp(\operatorname{Re} \sum_p g(p) p^{-s})$, where $p$ runs over the primes.

In the paper $\nu_2 = \gamma - M$, with $\gamma$ the Euler–Mascheroni constant and $M$ the
Meissel–Mertens constant; the prime series above is the form of $\nu_2$ used in its proof.

Source: Matteo Bordignon and Forrest J. Francis, *Explicit Improvements to the Burgess Bound via
Pólya--Vinogradov*, INTEGERS 24 (2024), Article A66, Lemma 9 (`integers-2024-A66-lem-9`). -/
public theorem norm_LSeries_le_exp_nu₂_mul_exp_re_sum_primes
    {g : ArithmeticFunction ℂ} (hg₁ : g 1 = 1) (hmul : g.IsCompletelyMultiplicative)
    (hg : ∀ n, ‖g n‖ ≤ 1) :
    (∑' p : Nat.Primes, (-log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) ≤ 0.316 ∧
      ∀ s : ℂ, 1 < s.re →
        ‖LSeries (⇑g) s‖ ≤ exp (∑' p : Nat.Primes, (-log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) *
          exp (∑' p : Nat.Primes, g p / (p : ℂ) ^ s).re
    := by
  refine ⟨tsum_logRemainder_le, fun s hs ↦ ?_⟩
  exact norm_LSeries_le_prime_sum hg₁ hmul hg hs

end

end MetaMathlibExt
