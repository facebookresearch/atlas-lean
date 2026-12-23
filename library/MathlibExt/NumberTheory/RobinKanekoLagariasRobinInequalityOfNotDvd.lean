/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Primorial
public import MathlibExt.NumberTheory.RobinKanekoLagarias
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs
public import MathlibExt.NumberTheory.RobinKanekoLagariasExpFiveDivLogBoundLt
public import MathlibExt.NumberTheory.RobinKanekoLagariasExpHarmonicMulLogDivMonotoneOn
public import MathlibExt.NumberTheory.HarmonicExtensionNatCast
public import MathlibExt.NumberTheory.HarmonicExtensionLogBound
public import MathlibExt.NumberTheory.RobinKanekoLagariasLeastCounterexampleSuperabundant
public import MathlibExt.NumberTheory.RobinExceptionalCount
public import MathlibExt.NumberTheory.RobinAvoidedPrimeBounds
public import MathlibExt.NumberTheory.RobinKanekoLagariasExpHarmonicExtensionMulLogDivMonotoneOn
public import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMul
public import MathlibExt.NumberTheory.RobinKanekoLagariasHarmonicExtensionMulLogDivSqLtDeriv
public import MathlibExt.NumberTheory.RobinKanekoLagariasLogLogPrimorialDivPrimeGt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import MathlibExt.NumberTheory.ArithmeticFunction.AbundancyIndex
import MathlibExt.NumberTheory.Harmonic.EulerMascheroniDecimal

/-!
# Robin's inequality with a missing prime

`MetaMathlibExt.robin_inequality_of_not_dvd` proves Robin's inequality for natural numbers
$n > 5040$ that are not divisible by at least one of $2,3,5$. We adjoin a missing prime
to the prime divisors of $n$. If this gives $k$ primes, comparison with the first $k$
primes bounds $\sigma(n)/n$ from above and $n$ from below. For large $k$, we bound the
Euler product using a factorial estimate. For small $k$, we use finite rational bounds
and, when necessary, the exponent of $2$ in $n$.

## References

* Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
  Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Theorem 4.
-/

namespace MetaMathlibExt

open Finset Real

private def eulerProduct (m : ℕ) : ℚ :=
  ∏ q ∈ m.primesLE, (q : ℚ) / ((q : ℚ) - 1)

private lemma cast_eulerProduct (m : ℕ) :
    (eulerProduct m : ℝ) = ∏ q ∈ m.primesLE, (q : ℝ) / ((q : ℝ) - 1) := by
  simp [eulerProduct]

private lemma eulerProduct_mono {a b : ℕ} (hab : a ≤ b) :
    (eulerProduct a : ℝ) ≤ eulerProduct b := by
  rw [cast_eulerProduct, cast_eulerProduct]
  have h (q : ℕ) (hq : q.Prime) : (1 : ℝ) ≤ (q : ℝ) / (q - 1) := by
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    exact (le_div_iff₀ (sub_pos.mpr hq')).2 (by linarith)
  exact prod_le_prod_of_subset_of_one_le₀ (Nat.primesLE_mono hab)
    (fun q hq => zero_le_one.trans (h q (Nat.prime_of_mem_primesLE hq)))
    (fun q hq _ => h q (Nat.prime_of_mem_primesLE hq))

private lemma log_lower_of_pow {x : ℝ} {d k : ℕ} (h : (2 : ℝ) ^ d ≤ x ^ k)
    (hx : 0 < x) : (693 : ℝ) * d / 1000 ≤ k * log x := by
  have hlog : (d : ℝ) * log 2 ≤ (k : ℝ) * log x := by
    simpa only [Real.log_pow] using (log_le_log_iff (by positivity) (pow_pos hx k)).2 h
  linarith only [hlog, mul_le_mul_of_nonneg_left
    (by linarith [log_two_gt_d9] : (693 : ℝ) / 1000 ≤ log 2) (Nat.cast_nonneg d)]

private lemma log_log_mono_nat {x n : ℕ} (hx : 1 < x) (hxn : x ≤ n) :
    log (log (x : ℝ)) ≤ log (log (n : ℝ)) := by
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  exact log_le_log (log_pos hx') (log_le_log (by positivity) (by exact_mod_cast hxn))

-- Two power comparisons certify successive lower bounds for log x and log (log x).
private lemma euler_block (c : ℚ) (b x d e : ℕ) (hx : 1 < x) (hd : 0 < d)
    (h₁ : 2 ^ d ≤ x ^ 8) (h₂ : 2 ^ e * 8000 ^ 64 ≤ (693 * d) ^ 64)
    (h₃ : c * eulerProduct b ≤ (89 / 50 : ℚ) * (693 * (e : ℚ) / 64000))
    {m n : ℕ} (hc : 0 ≤ c) (hm : m ≤ b) (hn : x ≤ n) :
    (c : ℝ) * eulerProduct m ≤ (89 / 50 : ℝ) * log (log n) := by
  have h₁' := log_lower_of_pow (x := (x : ℝ)) (d := d) (k := 8)
    (by exact_mod_cast h₁) (by positivity)
  norm_num at h₁'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hy : (0 : ℝ) < 693 * d / 8000 := by positivity
  have h₂' : (2 : ℝ) ^ e ≤ (693 * d / 8000) ^ 64 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast h₂
  have hlog := log_lower_of_pow h₂' hy
  norm_num at hlog
  have h₃' : (c : ℝ) * eulerProduct b ≤ (89 / 50 : ℝ) * (693 * (e : ℝ) / 64000) := by
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr h₃
  have hlog' := log_le_log hy (by linarith : (693 : ℝ) * d / 8000 ≤ log x)
  calc
    _ ≤ (c : ℝ) * eulerProduct b := mul_le_mul_of_nonneg_left
      (eulerProduct_mono hm) (by exact_mod_cast hc)
    _ ≤ (89 / 50 : ℝ) * (693 * (e : ℝ) / 64000) := h₃'
    _ ≤ _ := by linarith only [hlog, hlog', log_log_mono_nat hx hn]

private noncomputable def weightedPrimes (m : ℕ) : ℝ :=
  ∑ q ∈ m.primesLE, log q / q

-- An upper bound for the right Riemann sum of log on the integers.
private lemma log_factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * log n - n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ht := one_sub_inv_le_log_of_pos
      (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / n)
    rw [log_div (by positivity) hn'.ne', inv_div] at ht
    have he : (1 - (n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 := by
      field_simp
      ring
    have hstep := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n : ℝ) + 1)
    rw [he] at hstep
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity)]
    linarith only [ih, hstep]

private lemma log_factorial_saving (n : ℕ) (hn : 256 ≤ n) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n - (97 / 100 : ℝ) * n := by
  have h := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 256)
  rw [log_div (by positivity) (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num,
    Real.log_pow] at h
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [log_factorial_upper n (by omega), log_two_lt_d9]

private def reservedPowers : Finset ℕ := {4, 8, 9, 16, 25, 27, 32, 49, 121}

private noncomputable def factorialContribution (n d : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt d * ((n : ℝ) / d - 1)

private lemma reserved_contribution (n : ℕ) (hn : 256 ≤ n) :
    (55 / 100 : ℝ) * n ≤ ∑ d ∈ reservedPowers, factorialContribution n d := by
  have hpow {q k : ℕ} (hq : q.Prime) (hk : k ≠ 0) :
      ArithmeticFunction.vonMangoldt (q ^ k) = log q := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hq]
  norm_num [reservedPowers, factorialContribution]
  rw [show ArithmeticFunction.vonMangoldt 4 = log 2 from hpow Nat.prime_two (k := 2) (by decide),
    show ArithmeticFunction.vonMangoldt 8 = log 2 from hpow Nat.prime_two (k := 3) (by decide),
    show ArithmeticFunction.vonMangoldt 9 = log 3 from hpow Nat.prime_three (k := 2) (by decide),
    show ArithmeticFunction.vonMangoldt 16 = log 2 from hpow Nat.prime_two (k := 4) (by decide),
    show ArithmeticFunction.vonMangoldt 25 = log 5 from
      hpow (q := 5) (by decide) (k := 2) (by decide),
    show ArithmeticFunction.vonMangoldt 27 = log 3 from hpow Nat.prime_three (k := 3) (by decide),
    show ArithmeticFunction.vonMangoldt 32 = log 2 from hpow Nat.prime_two (k := 5) (by decide),
    show ArithmeticFunction.vonMangoldt 49 = log 7 from
      hpow (q := 7) (by decide) (k := 2) (by decide),
    show ArithmeticFunction.vonMangoldt 121 = log 11 from
      hpow (q := 11) (by decide) (k := 2) (by decide)]
  have h7 := log_le_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 7)
  have h11 := log_le_log (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) ≤ 11)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h7
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h11
  norm_num at h7 h11
  have h7' : (1.38 : ℝ) ≤ log 7 := by linarith [log_two_gt_d9]
  have h11' : (2.07 : ℝ) ≤ log 11 := by linarith [log_two_gt_d9]
  have h7fac : 0 ≤ (n : ℝ) / 49 - 1 := by
    have hr : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h11fac : 0 ≤ (n : ℝ) / 121 - 1 := by
    have hr : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right log_three_gt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right log_five_gt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right h7' h7fac, mul_le_mul_of_nonneg_right h11' h11fac,
    log_two_lt_d9, log_three_lt_d9, log_five_lt_d9]

-- In log(n!), the selected higher prime powers contribute at least 0.55 n.
-- This leaves a saving of (0.97 + 0.55 - 1.39) n in the estimate for the prime terms.
private lemma factorial_controls_primes (m n : ℕ) (hn : 256 ≤ n)
    (hθ : log (primorial m : ℝ) ≤ (139 / 100 : ℝ) * n) :
    weightedPrimes m + (13 / 100 : ℝ) ≤ log n := by
  let w (d : ℕ) : ℝ := ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ)
  have hfact : ∑ d ∈ Ioc 0 n, w d = log (n.factorial : ℝ) := by
    unfold w
    rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, ArithmeticFunction.vonMangoldt_mul_zeta,
      ← Real.sum_log_eq_log_factorial]
    exact sum_congr rfl fun _ _ => ArithmeticFunction.log_apply
  let s := reservedPowers ∪ m.primesLE
  have hpos (d : ℕ) (hd : d ∈ s) : 0 < d := by
    rcases mem_union.mp hd with hd | hd
    · exact (by decide : ∀ d ∈ reservedPowers, 0 < d) d hd
    · exact (Nat.prime_of_mem_primesLE hd).pos
  have hw : ∑ d ∈ s, factorialContribution n d ≤ log (n.factorial : ℝ) := by
    rw [← hfact]
    calc
      _ ≤ ∑ d ∈ s, w d := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
        have hd' := hpos d hd
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        exact_mod_cast ((Nat.div_lt_iff_lt_mul hd').mp (Nat.lt_succ_self (n / d))).le
      _ = ∑ d ∈ s ∩ Ioc 0 n, w d := by
        symm
        refine sum_subset inter_subset_left fun d hd hmem => ?_
        have hdn : n < d := lt_of_not_ge
          (fun h => hmem (mem_inter.mpr ⟨hd, mem_Ioc.mpr ⟨hpos d hd, h⟩⟩))
        simp [w, Nat.div_eq_of_lt hdn]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
  have hdis : Disjoint reservedPowers m.primesLE := by
    rw [disjoint_left]
    intro d hd hprime
    exact (by decide : ∀ d ∈ reservedPowers, ¬ d.Prime) d hd (Nat.prime_of_mem_primesLE hprime)
  have he : ∑ d ∈ m.primesLE, factorialContribution n d =
      n * weightedPrimes m - log (primorial m : ℝ) := by
    rw [weightedPrimes, mul_sum, primorial_eq_prod_primesLE, Nat.cast_prod, Real.log_prod,
      ← sum_sub_distrib]
    · refine sum_congr rfl fun d hd => ?_
      rw [factorialContribution, ArithmeticFunction.vonMangoldt_apply_prime
        (Nat.prime_of_mem_primesLE hd)]
      ring
    · exact fun d hd => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hd).ne_zero
  change (∑ d ∈ reservedPowers ∪ m.primesLE, factorialContribution n d) ≤ _ at hw
  rw [sum_union hdis, he] at hw
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ))
  linarith only [hw, reserved_contribution n hn, log_factorial_saving n hn, hθ]

private lemma weightedPrimes_le_log (m : ℕ) (hm : 256 ≤ m) :
    weightedPrimes m + (13 / 100 : ℝ) ≤ log m := by
  apply factorial_controls_primes m m hm
  have h := log_le_log (by exact_mod_cast primorial_pos m)
    (by exact_mod_cast primorial_le_four_pow m : (primorial m : ℝ) ≤ 4 ^ m)
  rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
  norm_num at h
  linarith only [h, mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) m)]

private def integerWeight (q : ℕ) : ℕ := 100000 * Nat.log 2 (q ^ 16) / q

set_option maxHeartbeats 2000000 in
-- The kernel computes the rational product and integer weights for all 97 primes up to 512.
private lemma eulerProduct_base :
    (eulerProduct 512 : ℝ) ≤ (111 / 50 : ℝ) * (weightedPrimes 512 + 13 / 100) := by
  have hprod : eulerProduct 512 ≤ 1121 / 100 := by decide +kernel
  have hprod' : (eulerProduct 512 : ℝ) ≤ 1121 / 100 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hprod
  have hcount : 11390000 ≤ ∑ q ∈ Nat.primesLE 512, integerWeight q := by decide +kernel
  have hc : (11390000 : ℝ) ≤ ∑ q ∈ Nat.primesLE 512, (integerWeight q : ℝ) := by
    exact_mod_cast hcount
  have hsum : ∑ q ∈ Nat.primesLE 512, (integerWeight q : ℝ) ≤
      (1600000000 / 693 : ℝ) * weightedPrimes 512 := by
    rw [weightedPrimes, mul_sum]
    apply sum_le_sum
    intro q hq
    have hq0 : 0 < q := (Nat.prime_of_mem_primesLE hq).pos
    have hpow := Nat.pow_log_le_self 2 (pow_ne_zero 16 hq0.ne')
    have hlog := log_lower_of_pow (x := (q : ℝ)) (d := Nat.log 2 (q ^ 16)) (k := 16)
      (by exact_mod_cast hpow) (by positivity)
    have hmul : (integerWeight q : ℝ) * q ≤ 100000 * (Nat.log 2 (q ^ 16) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (100000 * Nat.log 2 (q ^ 16)) q
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    norm_num at hlog
    linarith only [hlog, hmul]
  linarith only [hprod', hc, hsum]

-- At a new prime q the product grows by a factor q/(q-1). The weighted sum plus
-- 0.13 grows by at least that factor since its new value is at most log q.
private lemma large_eulerProduct (m : ℕ) (hm : 512 ≤ m) :
    (eulerProduct m : ℝ) ≤ (111 / 50 : ℝ) * (weightedPrimes m + 13 / 100) := by
  induction m, hm using Nat.le_induction with
  | base => exact eulerProduct_base
  | succ m hm ih =>
    by_cases hp : (m + 1).Prime
    · have hs := weightedPrimes_le_log (m + 1) (by omega)
      rw [weightedPrimes, Nat.primesLE_succ, ite_eq_left hp,
        sum_insert (Nat.notMem_primesLE m)] at hs
      change log (↑(m + 1 : ℕ)) / ↑(m + 1 : ℕ) +
        weightedPrimes m + 13 / 100 ≤ _ at hs
      rw [cast_eulerProduct, weightedPrimes, Nat.primesLE_succ, ite_eq_left hp,
        prod_insert (Nat.notMem_primesLE m), sum_insert (Nat.notMem_primesLE m),
        ← cast_eulerProduct]
      change (↑(m + 1 : ℕ) : ℝ) / (↑(m + 1 : ℕ) - 1) * eulerProduct m ≤
        (111 / 50 : ℝ) * (log (↑(m + 1 : ℕ)) / ↑(m + 1 : ℕ) + weightedPrimes m + 13 / 100)
      have hp' : (1 : ℝ) < ↑(m + 1 : ℕ) := by exact_mod_cast hp.one_lt
      have hcancel : log (↑(m + 1 : ℕ) : ℝ) / ↑(m + 1 : ℕ) * ↑(m + 1 : ℕ) =
          log (↑(m + 1 : ℕ) : ℝ) := div_mul_cancel₀ _ (by positivity)
      rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hp')]
      linarith only [hcancel, hs, mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (m + 1))]
    · simpa only [cast_eulerProduct, weightedPrimes, Nat.primesLE_succ, ite_eq_right hp] using ih

private noncomputable def primeRatio (q : ℕ) : ℝ := (q : ℝ) / ((q : ℝ) - 1)

private lemma primeRatio_pos {q : ℕ} (hq : q.Prime) : 0 < primeRatio q := by
  have h : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  exact div_pos (by linarith) (sub_pos.mpr h)

private lemma primeRatio_le {q r : ℕ} (hq : q.Prime) (hqr : q ≤ r) :
    primeRatio r ≤ primeRatio q := by
  have h : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have h' : (q : ℝ) ≤ r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith) (sub_pos.mpr h)).2
  linarith

-- Outside the intersection, all primes on one side lie below all those on the other.
private lemma initial_primes_compare (s : Finset ℕ) (hs : s.Nonempty)
    (hprime : ∀ q ∈ s, q.Prime) :
    ∃ m, primorial m ≤ ∏ q ∈ s, q ∧
      (∏ q ∈ s, primeRatio q) ≤ eulerProduct m := by
  let m := Nat.nth Nat.Prime (s.card - 1)
  have hm : m.Prime := Nat.prime_nth_prime _
  have hc : m.primesLE.card = s.card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact (Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime _).trans
      (Nat.sub_add_cancel (card_pos.mpr hs))
  let u := m.primesLE ∩ s
  have hu : u ⊆ m.primesLE := inter_subset_left
  have hu' : u ⊆ s := inter_subset_right
  have he : (m.primesLE \ u).card = (s \ u).card := by
    rw [card_sdiff_of_subset hu, card_sdiff_of_subset hu', hc]
  have lo (q : ℕ) (hq : q ∈ m.primesLE \ u) : q ≤ m :=
    (Nat.mem_primesLE.mp (mem_sdiff.mp hq).1).1
  have hi (q : ℕ) (hq : q ∈ s \ u) : m ≤ q := by
    obtain ⟨hqs, hqu⟩ := mem_sdiff.mp hq
    exact le_of_not_gt fun h => hqu
      (mem_inter.mpr ⟨Nat.mem_primesLE.mpr ⟨h.le, hprime q hqs⟩, hqs⟩)
  refine ⟨m, ?_, ?_⟩
  · rw [primorial_eq_prod_primesLE, ← prod_sdiff hu, ← prod_sdiff hu']
    apply Nat.mul_le_mul_right
    calc
      _ ≤ ∏ _q ∈ m.primesLE \ u, m := prod_le_prod₀ (fun _ _ => Nat.zero_le _) lo
      _ = ∏ _q ∈ s \ u, m := by rw [prod_const, prod_const, he]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) hi
  · rw [cast_eulerProduct]
    change (∏ q ∈ s, primeRatio q) ≤ ∏ q ∈ m.primesLE, primeRatio q
    rw [← prod_sdiff hu', ← prod_sdiff hu]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun q hq =>
      (primeRatio_pos (hprime q (hu' hq))).le)
    calc
      _ ≤ ∏ _q ∈ s \ u, primeRatio m := prod_le_prod₀
        (fun q hq => (primeRatio_pos (hprime q (mem_sdiff.mp hq).1)).le)
        (fun q hq => primeRatio_le hm (hi q hq))
      _ = ∏ _q ∈ m.primesLE \ u, primeRatio m := by rw [prod_const, prod_const, he]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => (primeRatio_pos hm).le) fun q hq =>
        primeRatio_le (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1) (lo q hq)

private noncomputable def primePowerCorrection (n q : ℕ) : ℝ :=
  1 - 1 / (q : ℝ) ^ (n.factorization q + 1)

private lemma correction_bounds (n : ℕ) {q : ℕ} (hq : q.Prime) :
    0 ≤ primePowerCorrection n q ∧ primePowerCorrection n q ≤ 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
  have hpow : 1 ≤ (q : ℝ) ^ (n.factorization q + 1) := one_le_pow₀ hq'
  unfold primePowerCorrection
  constructor
  · exact sub_nonneg.mpr ((div_le_one (by positivity)).2 hpow)
  · exact sub_le_self _ (by positivity)

private lemma divisorRatio_eq (n : ℕ) (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 1 n : ℝ) / n =
      (∏ q ∈ n.primeFactors, primeRatio q) * ∏ q ∈ n.primeFactors, primePowerCorrection n q := by
  have hfac := Nat.prod_factorization_pow_eq_self hn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hfac
  conv_lhs =>
    lhs
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  conv_lhs => rhs; rw [← hfac]
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun q hq => ?_
  have hprime := Nat.prime_of_mem_primeFactors hq
  simp only [mul_one]
  rw [← ArithmeticFunction.sigma_one_apply_prime_pow hprime]
  have he := congrArg (fun x : ℚ => (x : ℝ))
    (Nat.abundancyIndex_prime_pow_eq q (n.factorization q) hprime)
  simpa only [Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_mul, Rat.cast_one, Rat.cast_pow, Rat.cast_sub, primeRatio,
    primePowerCorrection] using he

private lemma correction_product_le (n : ℕ) :
    (∏ q ∈ n.primeFactors, primePowerCorrection n q) ≤ 1 := by
  exact prod_le_one₀ (fun q hq => (correction_bounds n (Nat.prime_of_mem_primeFactors hq)).1)
    (fun q hq => (correction_bounds n (Nat.prime_of_mem_primeFactors hq)).2)

private lemma correction_product_le_two {n : ℕ} (h₂ : 2 ∈ n.primeFactors) :
    (∏ q ∈ n.primeFactors, primePowerCorrection n q) ≤ primePowerCorrection n 2 := by
  rw [← prod_erase_mul _ _ h₂]
  conv_rhs => rw [← one_mul (primePowerCorrection n 2)]
  apply mul_le_mul_of_nonneg_right _ (correction_bounds n Nat.prime_two).1
  exact prod_le_one₀
    (fun q hq => (correction_bounds n (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq))).1)
    (fun q hq => (correction_bounds n (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq))).2)

private lemma correction_two_le (n a : ℕ) (ha : n.factorization 2 ≤ a) :
    primePowerCorrection n 2 ≤ 1 - 1 / (2 : ℝ) ^ (a + 1) := by
  unfold primePowerCorrection
  norm_num only [Nat.cast_ofNat]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ ha))) _

private lemma primeFactors_mul_two_pow_dvd {n k : ℕ} (hn : n ≠ 0)
    (h₂ : 2 ∈ n.primeFactors) (hk : k + 1 ≤ n.factorization 2) :
    (∏ q ∈ n.primeFactors, q) * 2 ^ k ∣ n := by
  have hfac := Nat.prod_factorization_pow_eq_self hn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hfac
  rw [← prod_erase_mul _ _ h₂] at hfac ⊢
  rw [mul_assoc, ← pow_succ']
  conv_rhs => rw [← hfac]
  apply Nat.mul_dvd_mul
  · apply prod_dvd_prod_of_dvd
    intro q hq
    have hq' := mem_of_mem_erase hq
    have hp : 1 ≤ n.factorization q := by
      rw [← Nat.support_factorization] at hq'
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq')
    simpa only [pow_one] using pow_dvd_pow q hp
  · exact pow_dvd_pow 2 hk

private lemma gamma_exp_gt : (89 / 50 : ℝ) < exp eulerMascheroniConstant := by
  have he := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5772) 7
  norm_num [sum_range_succ, Nat.factorial] at he
  refine (lt_of_lt_of_le (by norm_num) he).trans ?_
  have hγ := eulerMascheroniConstant_mem_Ioo_decimal.1
  norm_num at hγ
  exact exp_lt_exp.mpr hγ

private lemma log_log_pos_of_large {n : ℕ} (hn : 5040 ≤ n) : 0 < log (log (n : ℝ)) := by
  apply log_pos
  have h : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hlog := log_le_log (by norm_num) h
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  norm_num at hlog
  linarith [log_two_gt_d9]

set_option maxHeartbeats 2000000 in
-- The kernel evaluates the primorial at 512 to certify that the floor of log n is large enough.
private lemma large_bound (m n p : ℕ) (hm : 512 ≤ m) (hp : 1 ≤ p) (hp5 : p ≤ 5)
    (h : primorial m ≤ p * n) : (eulerProduct m : ℝ) ≤ (111 / 50 : ℝ) * log (log n) := by
  have hpow : 5 * 2 ^ 400 ≤ primorial 512 := by decide +kernel
  have hn : 2 ^ 400 ≤ n := by
    exact Nat.le_of_mul_le_mul_left
      (hpow.trans ((primorial_mono hm).trans (h.trans (Nat.mul_le_mul_right n hp5))))
      (by decide : 0 < 5)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr ((pow_pos (by decide : 0 < (2 : ℕ)) 400).trans_le hn)
  have ht := log_lower_of_pow (x := (n : ℝ)) (d := 400) (k := 1)
    (by simpa only [pow_one, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hn : ((2 ^ 400 : ℕ) : ℝ) ≤ n)) hn0
  norm_num at ht
  let k := ⌊log (n : ℝ)⌋₊
  have hk : 256 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk' : (256 : ℝ) ≤ k := by exact_mod_cast hk
  have hf : log (n : ℝ) < k + 1 := Nat.lt_floor_add_one _
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hl := log_le_log (by exact_mod_cast primorial_pos m)
    (by exact_mod_cast h : (primorial m : ℝ) ≤ (p : ℝ) * n)
  rw [log_mul hp'.ne' (by positivity)] at hl
  have hlogp : log (p : ℝ) ≤ log 5 := log_le_log hp' (by exact_mod_cast hp5)
  have hweighted : weightedPrimes m + 13 / 100 ≤ log k := factorial_controls_primes m k hk
    (by linarith only [hk', hf, hl, hlogp, log_five_lt_d9])
  exact (large_eulerProduct m hm).trans (mul_le_mul_of_nonneg_left
    (hweighted.trans (log_le_log (by positivity) (Nat.floor_le (by linarith)))) (by norm_num))

set_option maxHeartbeats 3000000 in
-- The six intervals require kernel checks of primorials, large powers and rational products.
private lemma medium_bound {m n : ℕ} (hm : 19 ≤ m) (hm' : m ≤ 512)
    (h : primorial m ≤ 5 * n) :
    (4 / 5 : ℝ) * eulerProduct m ≤ (89 / 50 : ℝ) * log (log n) := by
  have step (a b d e : ℕ) (ha : a ≤ m) (hb : m ≤ b)
      (hx : 1 < primorial a / 5) (hd : 0 < d)
      (h₁ : 2 ^ d ≤ (primorial a / 5) ^ 8)
      (h₂ : 2 ^ e * 8000 ^ 64 ≤ (693 * d) ^ 64)
      (h₃ : (4 / 5 : ℚ) * eulerProduct b ≤ (89 / 50 : ℚ) * (693 * (e : ℚ) / 64000)) :
      (4 / 5 : ℝ) * eulerProduct m ≤ (89 / 50 : ℝ) * log (log n) := by
    have hn : primorial a / 5 ≤ n := by
      apply Nat.div_le_of_le_mul
      simpa only [Nat.mul_comm n 5] using (primorial_mono ha).trans h
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      euler_block (4 / 5) b (primorial a / 5) d e hx hd h₁ h₂ h₃ (by norm_num) hb hn
  by_cases h22 : m ≤ 22
  · exact step 19 22 167 246 hm h22 (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h30 : m ≤ 30
  · exact step 23 30 203 264 (by omega) h30 (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h46 : m ≤ 46
  · exact step 31 46 281 294 (by omega) h46 (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h88 : m ≤ 88
  · exact step 47 88 454 339 (by omega) h88 (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h210 : m ≤ 210
  · exact step 89 210 894 401 (by omega) h210 (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact step 211 512 2219 485 (by omega) hm' (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- A small exponent of 2 improves the upper bound on the divisor sum. A large one
-- improves the lower bound on n by a power of 2 beyond the factor in the primorial.
private lemma small_five_bound (m n : ℕ) (hm : m ≤ 18) (hn : 5040 ≤ n)
    (hsize : primorial m ≤ 5 * n)
    (hsize₂ : ∀ k : ℕ, k + 1 ≤ n.factorization 2 → primorial m * 2 ^ k ≤ 5 * n)
    {z : ℝ} (hz : z ≤ (4 / 5 : ℝ) * eulerProduct m)
    (hz₂ : z ≤ ((4 / 5 : ℝ) * eulerProduct m) * primePowerCorrection n 2) :
    z ≤ (89 / 50 : ℝ) * log (log n) := by
  have hprod : 0 ≤ (eulerProduct m : ℝ) := by
    rw [cast_eulerProduct]
    exact prod_nonneg fun q hq => (primeRatio_pos (Nat.prime_of_mem_primesLE hq)).le
  have cap (a : ℕ) (ha : n.factorization 2 ≤ a) :
      z ≤ ((4 / 5 : ℝ) * (1 - 1 / (2 : ℝ) ^ (a + 1))) * eulerProduct m := by
    rw [mul_right_comm]
    exact hz₂.trans (mul_le_mul_of_nonneg_left (correction_two_le n a ha) (by positivity))
  have size {a k x : ℕ} (ha : a ≤ m) (hk : k + 1 ≤ n.factorization 2)
      (hx : 5 * x ≤ primorial a * 2 ^ k) : x ≤ n := by
    exact Nat.le_of_mul_le_mul_left
      (hx.trans ((Nat.mul_le_mul_right _ (primorial_mono ha)).trans (hsize₂ k hk)))
      (by decide : 0 < 5)
  by_cases hm10 : m ≤ 10
  · refine hz.trans ?_
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      euler_block (4 / 5) 10 5040 98 197 (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hm10 hn
  by_cases hm12 : m ≤ 12
  · by_cases ha : n.factorization 2 ≤ 4
    · refine (cap 4 ha).trans ?_
      have h := euler_block (31 / 40) 12 5040 98 197 (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hm12 hn
      norm_num at h ⊢
      exact h
    · refine hz.trans ?_
      have h := euler_block (4 / 5) 12 7392 102 201 (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
        hm12 (size (a := 11) (k := 4) (by omega) (by omega) (by decide +kernel))
      norm_num at h ⊢
      exact h
  by_cases hm16 : m ≤ 16
  · by_cases ha : n.factorization 2 ≤ 2
    · have hn' : 6006 ≤ n := by
        have h := (by decide +kernel : 5 * 6006 ≤ primorial 13).trans
          ((primorial_mono (by omega)).trans hsize)
        omega
      refine (cap 2 ha).trans ?_
      have h := euler_block (7 / 10) 16 6006 100 199 (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hm16 hn'
      norm_num at h ⊢
      exact h
    · by_cases hb : n.factorization 2 ≤ 3
      · refine (cap 3 hb).trans ?_
        have h := euler_block (3 / 4) 16 24024 116 213 (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hm16
          (size (a := 13) (k := 2) (by omega) (by omega) (by decide +kernel))
        norm_num at h ⊢
        exact h
      · refine hz.trans ?_
        have h := euler_block (4 / 5) 16 48048 124 219 (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hm16
          (size (a := 13) (k := 3) (by omega) (by omega) (by decide +kernel))
        norm_num at h ⊢
        exact h
  by_cases ha : n.factorization 2 ≤ 2
  · have hn' : 102102 ≤ n := by
      have h := (by decide +kernel : 5 * 102102 ≤ primorial 17).trans
        ((primorial_mono (by omega)).trans hsize)
      omega
    refine (cap 2 ha).trans ?_
    have h := euler_block (7 / 10) 18 102102 133 225 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hm hn'
    norm_num at h ⊢
    exact h
  · refine hz.trans ?_
    have h := euler_block (4 / 5) 18 408408 149 236 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) hm
      (size (a := 17) (k := 2) (by omega) (by omega) (by decide +kernel))
    norm_num at h ⊢
    exact h

private lemma normalized_bound (p n : ℕ) (hp : p.Prime) (hp5 : p ≤ 5)
    (hn : 5040 < n) (hdvd : ¬ p ∣ n) (h₂ : p = 5 → 2 ∣ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) / n ≤ (89 / 50 : ℝ) * log (log n) := by
  have hn0 : n ≠ 0 := by omega
  have hpnot : p ∉ n.primeFactors := fun h => hdvd (Nat.dvd_of_mem_primeFactors h)
  let s := insert p n.primeFactors
  obtain ⟨m, hsize, hprod⟩ := initial_primes_compare s ⟨p, mem_insert_self _ _⟩
    (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hp
      · exact Nat.prime_of_mem_primeFactors hq)
  rw [prod_insert hpnot] at hsize hprod
  let P : ℝ := ∏ q ∈ n.primeFactors, primeRatio q
  have hP : 0 ≤ P := prod_nonneg fun q hq => (primeRatio_pos (Nat.prime_of_mem_primeFactors hq)).le
  have hR : 0 ≤ (eulerProduct m : ℝ) := (mul_nonneg (primeRatio_pos hp).le hP).trans hprod
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp5' : (p : ℝ) ≤ 5 := by exact_mod_cast hp5
  let c : ℝ := ((p : ℝ) - 1) / p
  have hP' : P ≤ c * eulerProduct m := by
    have hc : c * primeRatio p = 1 := by
      dsimp [c, primeRatio]
      field_simp
    have hh := mul_le_mul_of_nonneg_left hprod (by dsimp [c]; positivity : 0 ≤ c)
    simpa only [← mul_assoc, hc, one_mul] using hh
  have hc (b : ℝ) (hb : (p : ℝ) ≤ b) (hb' : 0 < b) : c ≤ (b - 1) / b := by
    exact (div_le_div_iff₀ (by positivity) hb').2 (by linarith)
  have hP5 : P ≤ (4 / 5 : ℝ) * eulerProduct m :=
    hP'.trans (mul_le_mul_of_nonneg_right ((hc 5 hp5' (by norm_num)).trans (by norm_num)) hR)
  have hσ := divisorRatio_eq n hn0
  let z : ℝ := (ArithmeticFunction.sigma 1 n : ℝ) / n
  have hz : z ≤ P := by
    change (ArithmeticFunction.sigma 1 n : ℝ) / n ≤ P
    rw [hσ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (correction_product_le n) hP
  have hnsize : primorial m ≤ p * n :=
    hsize.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)))
  have hnsize5 : primorial m ≤ 5 * n := hnsize.trans (Nat.mul_le_mul_right n hp5)
  by_cases hlarge : 512 ≤ m
  · have hb := large_bound m n p hlarge hp.one_le hp5 hnsize
    refine (hz.trans hP5).trans ?_
    linarith only [hb, (log_log_pos_of_large hn.le).le]
  by_cases hmedium : 19 ≤ m
  · exact (hz.trans hP5).trans (medium_bound hmedium (by omega) hnsize5)
  by_cases hp3 : p ≤ 3
  · have hc3 := hc 3 (by exact_mod_cast hp3) (by norm_num)
    norm_num at hc3
    have hbound : (2 / 3 : ℝ) * eulerProduct m ≤ (89 / 50 : ℝ) * log (log n) := by
      have h := euler_block (2 / 3) 18 5040 98 197 (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
        (by omega : m ≤ 18) hn.le
      norm_num at h
      exact h
    exact (hz.trans hP').trans ((mul_le_mul_of_nonneg_right hc3 hR).trans hbound)
  have hpEq : p = 5 := by
    have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    omega
  have h₂mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h₂ hpEq, hn0⟩
  have hsize₂ (k : ℕ) (hk : k + 1 ≤ n.factorization 2) :
      primorial m * 2 ^ k ≤ 5 * n := by
    have hle := Nat.le_of_dvd (by omega : 0 < n) (primeFactors_mul_two_pow_dvd hn0 h₂mem hk)
    calc
      primorial m * 2 ^ k ≤ (p * ∏ q ∈ n.primeFactors, q) * 2 ^ k :=
        Nat.mul_le_mul_right _ hsize
      _ ≤ 5 * n := by rw [mul_assoc, hpEq]; exact Nat.mul_le_mul_left _ hle
  have hz₂ : z ≤ ((4 / 5 : ℝ) * eulerProduct m) * primePowerCorrection n 2 := by
    change (ArithmeticFunction.sigma 1 n : ℝ) / n ≤ _
    rw [hσ]
    exact mul_le_mul hP5 (correction_product_le_two h₂mem)
      (prod_nonneg fun _ hq => (correction_bounds n (Nat.prime_of_mem_primeFactors hq)).1)
      (by positivity)
  exact small_five_bound m n (by omega) hn.le hnsize5 hsize₂ (hz.trans hP5) hz₂

@[expose] public section

open Filter Topology Real

/-- **Robin's inequality for $n > 5040$ when one of $2, 3, 5$ does not divide $n$.** Let
$\sigma(n)$ denote the sum of the divisors of $n$ and $\gamma$ the Euler–Mascheroni constant.
Let $p \in \{2, 3, 5\}$ and let $n > 5040$ be a natural number not divisible by $p$. Then Robin's
inequality $\sigma(n) < e^{\gamma} n \log \log n$ holds.


Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Theorem 4 (`integers-2026-A86-thm-4`).
-/
public theorem robin_inequality_of_not_dvd (p : ℕ) (hp : p ∈ ({2, 3, 5} : Finset ℕ))
    (n : ℕ) (hn : 5040 < n) (hdvd : ¬ p ∣ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)
    := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [mul_right_comm (exp _), ← div_lt_iff₀ hn']
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right gamma_exp_gt (log_log_pos_of_large hn.le))
  by_cases h₂ : 2 ∣ n
  · simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hdvd h₂).elim
    · exact normalized_bound 3 n Nat.prime_three (by decide) hn hdvd (fun _ => h₂)
    · exact normalized_bound 5 n (by decide) (by decide) hn hdvd (fun _ => h₂)
  · exact normalized_bound 2 n Nat.prime_two (by decide) hn h₂ (by omega)

end

end MetaMathlibExt
