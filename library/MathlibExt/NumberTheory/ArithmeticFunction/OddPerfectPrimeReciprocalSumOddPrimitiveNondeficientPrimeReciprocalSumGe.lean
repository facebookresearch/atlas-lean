/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumPrimitiveNondeficientPrimeReciprocalSumGe
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound
import MathlibExt.NumberTheory.PrimeCounting.ExplicitPrimeEstimates
import MathlibExt.NumberTheory.PrimeInterval.Breusch.Theta
import MathlibExt.NumberTheory.PrimeInterval.Breusch.Upper
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Linarith

/-!
# Prime reciprocal sums of odd primitive non-deficient numbers
-/

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted

namespace MetaMathlibExt

/-- For every natural number `n`, `log H(n)` is the sum of `1 / p` and of
`log (p / (p - 1)) - 1 / p` over the distinct prime factors of `n`, with both sums empty
at zero. This isolates the decomposition in `primitiveNondeficient_primeReciprocalSum_ge`. -/
private lemma log_abundancySup_eq_sum_add_excess (n : ℕ) :
    Real.log (abundancySup n : ℝ) = ∑ p ∈ n.primeFactors, (1 : ℝ) / p
      + ∑ p ∈ n.primeFactors, (Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ)) := by
  have hne : ∀ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≠ 0 := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact (div_pos (zero_lt_one.trans hp1) (sub_pos.mpr hp1)).ne'
  rw [abundancySup_cast, Real.log_prod hne, Finset.sum_sub_distrib, add_sub_cancel]

open Chebyshev Finset Real

-- The second term of `F` accounts for the unused part of the upper bound on θ.
private lemma weighted_prime_tail {m : ℕ} (hm : 0 < m) {U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ k : ℕ, m ≤ k → theta k ≤ U * k) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ m < p) :
    ∑ p ∈ s, log p / ((p : ℝ) * (p - 1 : ℝ)) ≤
      (2 * U - theta m / m + U / m) / ((m : ℝ) + 1) := by
  let F (k : ℕ) := U / k + (U * k - theta k) / ((k : ℝ) * (k + 1 : ℝ))
  let w (p : ℕ) := (if p.Prime then log p else 0) / ((p : ℝ) * (p - 1 : ℝ))
  have step (k : ℕ) (hk : m ≤ k) : w (k + 1) + F (k + 1) ≤ F k := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hm.trans_le hk
    have hθ : theta ((k + 1 : ℕ) : ℝ) = theta k + if (k + 1).Prime then
        log ((k + 1 : ℕ) : ℝ) else 0 := by
      simp only [theta, Nat.floor_natCast, sum_filter, sum_Ioc_succ_top (Nat.zero_le k)]
    have hD := sub_nonneg.mpr (hu (k + 1) (by omega))
    dsimp only [F, w]
    rw [eq_sub_of_add_eq' hθ.symm]
    push_cast at hD ⊢
    rw [add_sub_cancel_right]
    refine add_le_add le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_left hD
      (show 0 < ((k : ℝ) + 1) * k by positivity) (by nlinarith))) |>.trans ?_
    apply le_of_eq
    field_simp
    ring
  have partial_sum (M : ℕ) (hM : m ≤ M) : ∑ p ∈ Ioc m M, w p + F M ≤ F m := by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ioc_succ_top hk, add_assoc]
      exact (add_le_add le_rfl (step k hk)).trans ih
  let M := max m (s.sup id)
  have hM : m ≤ M := le_max_left _ _
  have hF : 0 ≤ F M := add_nonneg (by positivity)
    (div_nonneg (sub_nonneg.mpr (hu M hM)) (by positivity))
  calc
    _ = ∑ p ∈ s, w p := sum_congr rfl fun p hp => by simp only [w, ite_eq_left (hs p hp).1]
    _ ≤ ∑ p ∈ Ioc m M, w p := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact fun p hp => mem_Ioc.mpr ⟨(hs p hp).2,
          (le_sup (f := id) hp).trans (le_max_right _ _)⟩
      · intro p hp _
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.one_le_of_lt (mem_Ioc.mp hp).1)
        exact div_nonneg (ite_nonneg (log_natCast_nonneg p) le_rfl)
          (mul_nonneg (by positivity) (sub_nonneg.mpr hp1))
    _ ≤ F m := (le_add_of_nonneg_right hF).trans (partial_sum M hM)
    _ = _ := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      dsimp only [F]
      field_simp
      ring

-- Below 65536 the log-log term compensates for the coarser bounds on θ.
-- From 65536 on, the sharper estimates suffice even without that term.
open MathlibExt.NumberTheory.BreuschWanted.Internal in
private lemma prime_tail_bound {m : ℕ} (hm : 23 ≤ m) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ m < p) :
    ∑ p ∈ s, log p / ((p : ℝ) * (p - 1 : ℝ)) ≤
      25 / 16 * (1 + 2 * log (log (m + 1 : ℝ)) / log (m + 1 : ℝ)) / (m + 1 : ℝ) := by
  have hm' : (23 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hy : exp 1 ≤ log (m + 1 : ℝ) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 16) (by linarith : 16 ≤ (m : ℝ) + 1)
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at h
    norm_num at h
    linarith [exp_one_lt_d9, log_two_gt_d9]
  have hy0 := (exp_pos 1).trans_le hy
  rcases lt_or_ge m 65536 with h | h
  · have hu (k : ℕ) (_ : m ≤ k) : theta k ≤ 1.23 * k := by
      have hb := U9_theta_le k (by positivity)
      rw [Nat.floor_natCast] at hb
      have hlog : log 3.4 ≤ 1.23 := by
        rw [show (3.4 : ℝ) = 34 / 10 by norm_num, log34div10_eq]
        linarith [log17_lt, log_five_gt_d9]
      rw [theta_eq_sum_primesLE_log, mul_comm]
      exact hb.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    refine (weighted_prime_tail (by omega : 0 < m) (by norm_num) hu s hs).trans ?_
    have h12 : log (m + 1 : ℝ) ≤ 12 := by
      have hq : (m : ℝ) + 1 ≤ 65536 := by exact_mod_cast (by omega : m + 1 ≤ 65536)
      refine (log_le_log (by positivity) hq).trans ?_
      rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, log_pow]
      norm_num
      linarith [log_two_lt_d9]
    have hlog : 1 / 5 ≤ log (log (m + 1 : ℝ)) / log (m + 1 : ℝ) := by
      refine le_trans ?_ (log_div_self_antitoneOn hy (hy.trans h12) h12)
      change 1 / 5 ≤ log 12 / 12
      rw [show (12 : ℝ) = 4 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_four_eq]
      linarith [log_two_gt_d9, log_three_gt_d9]
    have hθ : 1 / 3 ≤ theta m / m := (le_div_iff₀ hm0).2 (by
      linarith [chebyshev_theta_gt_one_third m (by linarith)])
    have he : 1.23 / (m : ℝ) ≤ 0.054 := (div_le_iff₀ hm0).2 (by linarith)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_div_assoc 2]
    linarith only [he, hθ, hlog]
  · have hlarge (k : ℕ) (hk : m ≤ k) := ExplicitPrimeEstimates.theta_bounds_of_65536_le k
      (by exact_mod_cast h.trans hk)
    refine (weighted_prime_tail (by omega : 0 < m) (by norm_num : (0 : ℝ) ≤ 1.11)
      (fun k hk => (hlarge k hk).1) s hs).trans ?_
    have hθ : 0.91 ≤ theta m / m := (le_div_iff₀ hm0).2 (hlarge m le_rfl).2
    have he : 1.11 / (m : ℝ) ≤ 0.05 := (div_le_iff₀ hm0).2 (by linarith)
    have hlog := log_nonneg (one_le_exp (by norm_num : (0 : ℝ) ≤ 1) |>.trans hy)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_div_assoc 2]
    linarith only [he, hθ, div_nonneg hlog hy0.le]

private lemma small_prime_correction {q : ℝ} (hq : 3 ≤ q) (hq' : q ≤ 24) :
    25 / (64 * q) ≤ 25 / (32 * q * log q) * (1 + 2 * log (log q) / log q) := by
  have hq0 : 0 < q := by linarith
  have hy : 1 ≤ log q := (le_log_iff_exp_le hq0).2 (by linarith [exp_one_lt_d9])
  have hy' : log q ≤ 3.2 := by
    refine (log_le_log hq0 hq').trans ?_
    rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
    linarith [log_two_lt_d9, log_three_lt_d9]
  have hl := le_log_one_add_of_nonneg (sub_nonneg.mpr hy)
  rw [add_sub_cancel] at hl
  have hl' : 0.47 * (log q - 1) ≤ log (log q) := by
    refine le_trans ?_ hl
    apply (le_div_iff₀ (by linarith)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')]
  have hy0 : 0 < log q := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')]

-- After multiplying by `2 log q`, the excess at each p is at most `log p / (p (p - 1))`.
private lemma prime_log_excess_le {q : ℕ} (hq : 24 ≤ q) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ q ≤ p) :
    ∑ p ∈ s, (log ((p : ℝ) / (p - 1 : ℝ)) - 1 / (p : ℝ)) ≤
      25 / (32 * (q : ℝ) * log q) * (1 + 2 * log (log q) / log q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hm : (23 : ℝ) ≤ m := by exact_mod_cast (by omega : 23 ≤ m)
  have hl : 0 < log (m + 1 : ℝ) := log_pos (by linarith)
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < 2 * log (m + 1 : ℝ) by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, log p / ((p : ℝ) * (p - 1 : ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      have hmp : (m : ℝ) + 1 ≤ p := by exact_mod_cast (hs p hp).2
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < p - 1 := by linarith
      have hr : 1 < (p : ℝ) / (p - 1 : ℝ) := (one_lt_div hp1).2 (by linarith)
      calc
        _ ≤ 2 * log (m + 1 : ℝ) * ((((p : ℝ) / (p - 1 : ℝ)) -
            ((p : ℝ) / (p - 1 : ℝ))⁻¹) / 2 - 1 / p) := by
          exact mul_le_mul_of_nonneg_left (sub_le_sub (log_lt_half_sub_inv hr).le le_rfl)
            (by positivity)
        _ = log (m + 1 : ℝ) / ((p : ℝ) * (p - 1 : ℝ)) := by field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_right (log_le_log (by positivity) hmp) (by positivity)
    _ ≤ _ := (prime_tail_bound (by omega : 23 ≤ m) s hs).trans (by
      apply le_of_eq
      field_simp
      ring)

/-- **Lower bound on the prime reciprocal sum of an odd primitive non-deficient number.** Let $n$
be an odd primitive non-deficient number with least prime factor $p_1$, let
$T(n) = \sum_{p \mid n} 1/p$ and $H(n) = \prod_{p \mid n} p/(p-1)$, with the sum and product over
the primes $p$ dividing $n$, and let $S = H(n) - 2$ be the surplus of $n$. Then
$T(n) \ge \log 2 - \frac{25}{32 p_1 \log p_1}
\left(1 + \frac{2 \log \log p_1}{\log p_1}\right) + \frac{S}{2} - \frac{S^2}{4}$.

The hypothesis that $n$ is odd is added: the statement as printed fails at $n = 6$.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Proposition 7 (`integers-2025-A59-prop-7`). -/
public theorem odd_primitiveNondeficient_primeReciprocalSum_ge
    (n : ℕ) (hodd : Odd n) (hn : IsPrimitiveNondeficient n) :
    Real.log 2 -
          25 / (32 * (n.minFac : ℝ) * Real.log n.minFac) *
            (1 + 2 * Real.log (Real.log n.minFac) / Real.log n.minFac) +
        ((abundancySup n : ℝ) - 2) / 2 - ((abundancySup n : ℝ) - 2) ^ 2 / 4 ≤
      ∑ p ∈ n.primeFactors, (1 : ℝ) / p := by
  rcases le_or_gt n.minFac 24 with hsmall | hlarge
  · have hn1 : n ≠ 1 := by
      rintro rfl
      have h := hn.1.2
      norm_num at h
    have h3 : 3 ≤ n.minFac := by
      have h2 := (Nat.minFac_prime hn1).two_le
      have hne : n.minFac ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr ((Nat.minFac_eq_two_iff n).mp h))
      omega
    have hc := small_prime_correction (q := n.minFac) (by exact_mod_cast h3)
      (by exact_mod_cast hsmall)
    linarith only [hc, primitiveNondeficient_primeReciprocalSum_ge n hn]
  · have he := prime_log_excess_le hlarge.le n.primeFactors fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.minFac_le_of_dvd
        (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)⟩
    have hS := slack_nonneg (S := (abundancySup n : ℝ) - 2) (by
      linarith only [one_le_abundancySup n])
    rw [add_sub_cancel] at hS
    linarith only [he, hS, log_abundancySup_eq_sum_add_excess n]

end MetaMathlibExt
