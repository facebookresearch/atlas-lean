/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Defs
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import MathlibExt.NumberTheory.PrimeCounting.ExplicitPrimeEstimates

/-!
# Logarithmic mass of the interval sieve

The prime factorization of the factorial gives the main term. Legendre's formula
controls its difference from the sieve mass, with a separate estimate for primes
larger than the square root of the cutoff.
-/

namespace Nat.SquareInterval

open Finset

private lemma log_factorial_succ (n : ℕ) :
    Real.log ((n + 1).factorial : ℝ) = Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.log_mul (by positivity) (by positivity)]

/-- The two bounds on the increment of the logarithm used in the factorial induction. -/
private lemma log_step {x : ℝ} (hx : 0 < x) :
    1 ≤ (x + 1) * (Real.log (x + 1) - Real.log x) ∧
      x * (Real.log (x + 1) - Real.log x) ≤ 1 := by
  have hx' : 0 < x + 1 := by positivity
  have hlo := Real.log_le_sub_one_of_pos (_root_.div_pos hx hx')
  have hhi := Real.log_le_sub_one_of_pos (_root_.div_pos hx' hx)
  rw [Real.log_div hx.ne' hx'.ne', div_sub_one hx'.ne'] at hlo
  rw [Real.log_div hx'.ne' hx.ne', div_sub_one hx.ne'] at hhi
  have hlo' := (le_div_iff₀ hx').1 hlo
  have hhi' := (le_div_iff₀ hx).1 hhi
  constructor <;> linarith only [hlo', hhi']

private lemma log_factorial_bounds (n : ℕ) :
    (n : ℝ) * Real.log ((n : ℝ) + 1) - n ≤ Real.log (n.factorial : ℝ) ∧
      Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [log_factorial_succ, Nat.cast_succ]
    obtain ⟨hlo, hhi⟩ := log_step (x := (n : ℝ) + 1) (by positivity)
    exact ⟨by linarith only [ih.1, hhi], by linarith only [ih.2, hlo]⟩

private lemma log_factorial_eq_prime_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  congr 1
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, hd, _⟩ ↦ ⟨hp.dvd_factorial.mp hd, hp⟩,
    fun ⟨hpn, hp⟩ ↦ ⟨hp, hp.dvd_factorial.mpr hpn, Nat.factorial_ne_zero n⟩⟩

private lemma log_factorial_le_mass (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * logMass n := by
  rw [log_factorial_eq_prime_sum, logMass, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primesLE hp
  have hval : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 (Nat.factorization_factorial_le_div_pred hp' n)
    exact h.trans (by simpa only [Nat.cast_sub hp'.one_le, Nat.cast_one] using
      (Nat.cast_div_le (α := ℝ) (m := n) (n := p - 1)))
  calc
    _ ≤ ((n : ℝ) / ((p : ℝ) - 1)) * Real.log p :=
      mul_le_mul_of_nonneg_right hval (Real.log_natCast_nonneg p)
    _ = _ := by ring

/-- The weighted deficit after subtracting the first `log p` from the floor error. -/
private noncomputable def factorialError (n p : ℕ) : ℝ :=
  ((n : ℝ) / ((p : ℝ) - 1) - (n.factorial.factorization p : ℝ)) * Real.log p - Real.log p

private lemma factorialError_le_log {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    factorialError n p ≤ Real.log n := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hdigits := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have hrepr := congrArg (fun k : ℕ ↦ (k : ℝ)) hdigits
  push_cast [Nat.cast_sub hp.one_le, Nat.cast_sub (Nat.digit_sum_le p n)] at hrepr
  have hsum := List.sum_le_length_nsmul (p.digits n) (p - 1) fun d hd ↦ by
    have := Nat.digits_lt_base hp.one_lt hd
    omega
  rw [Nat.length_digits p n hp.one_lt hn, nsmul_eq_mul] at hsum
  have hsum' := (Nat.cast_le (α := ℝ)).2 hsum
  push_cast [Nat.cast_sub hp.one_le] at hsum'
  have hval : (n : ℝ) / ((p : ℝ) - 1) - (n.factorial.factorization p : ℝ) ≤
      (p.log n : ℝ) + 1 := by
    apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ (sub_pos.mpr hp')).2
    linarith only [hrepr, hsum']
  have hpow : (p : ℝ) ^ p.log n ≤ n := by exact_mod_cast Nat.pow_log_le_self p hn
  have hlog := Real.log_le_log (by positivity : 0 < (p : ℝ) ^ p.log n) hpow
  rw [Real.log_pow] at hlog
  unfold factorialError
  linarith only [hlog, mul_le_mul_of_nonneg_right hval (Real.log_natCast_nonneg p)]

private lemma factorialError_le_tail {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hpn : p ≤ n) (hlarge : n < p ^ 2) :
    factorialError n p ≤ ((n : ℝ) * Real.log n) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp₀ : (0 : ℝ) < p := by linarith
  have hp₁ := sub_pos.mpr hp'
  have hval : n.factorial.factorization p = n / p := by
    rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow hn hlarge)]
    norm_num [show Ico (1 : ℕ) 2 = {1} by decide]
  have hdiv : (n : ℝ) < ((↑(n / p) : ℝ) + 1) * p := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp.pos).1 (Nat.lt_succ_self (n / p))
  have hdiff : (n : ℝ) / ((p : ℝ) - 1) =
      (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp
    ring
  have herror : (n : ℝ) / ((p : ℝ) - 1) - (n.factorial.factorization p : ℝ) ≤
      1 + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [hval, hdiff]
    linarith only [(div_lt_iff₀ hp₀).2 hdiv]
  have hw := mul_le_mul_of_nonneg_right herror (Real.log_natCast_nonneg p)
  have ht := mul_le_mul_of_nonneg_left
    (Real.log_le_log hp₀ (Nat.cast_le.mpr hpn))
    (show 0 ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) by positivity)
  calc
    factorialError n p ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) * Real.log p := by
      unfold factorialError
      linarith only [hw]
    _ ≤ _ := ht
    _ = _ := by ring

private lemma prime_tail_le {s n : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    ∑ p ∈ (primesLE n).filter (s < ·), (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      1 / (s : ℝ) := by
  let f (k : ℕ) : ℝ := -(1 / ((k : ℝ) - 1))
  calc
    _ ≤ ∑ p ∈ Ico (s + 1) (n + 1), (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp, hsp⟩ := mem_filter.mp hp
        exact mem_Ico.mpr ⟨Nat.succ_le_of_lt hsp, Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp)⟩
      · intro p hp _
        have hsp := (mem_Ico.mp hp).1
        have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
        positivity
    _ = ∑ p ∈ Ico (s + 1) (n + 1), (f (p + 1) - f p) := by
      refine sum_congr rfl fun p hp ↦ ?_
      have hsp := (mem_Ico.mp hp).1
      have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      have hp₀ : (p : ℝ) ≠ 0 := by positivity
      have hp₁ := (sub_pos.mpr hp').ne'
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      ring
    _ = 1 / (s : ℝ) - 1 / (n : ℝ) := by
      rw [Finset.sum_Ico_sub (f := f) (Nat.succ_le_succ hsn)]
      simp only [f, Nat.cast_succ, add_sub_cancel_right]
      ring
    _ ≤ _ := _root_.sub_le_self _ (by positivity)

private lemma sum_factorialError_le (n : ℕ) (hn : n ≠ 0) (hs : 0 < n.sqrt) :
    ∑ p ∈ primesLE n, factorialError n p ≤
      (n.sqrt : ℝ) * Real.log n + (n : ℝ) * Real.log n / (n.sqrt : ℝ) := by
  have hsplit := sum_filter_add_sum_filter_not (primesLE n) (fun p ↦ p ≤ n.sqrt) (factorialError n)
  simp only [not_le] at hsplit
  rw [← hsplit]
  apply _root_.add_le_add
  · calc
      _ ≤ ∑ _p ∈ (primesLE n).filter (· ≤ n.sqrt), Real.log n := by
        exact sum_le_sum fun p hp ↦
          factorialError_le_log hn (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (Real.log_natCast_nonneg n)
        have hcard : #((primesLE n).filter (· ≤ n.sqrt)) ≤ #(Icc 1 n.sqrt) := by
          refine card_le_card fun p hp ↦ ?_
          obtain ⟨hp, hps⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, hps⟩
        simpa using hcard
  · calc
      _ ≤ ∑ p ∈ (primesLE n).filter (n.sqrt < ·),
          ((n : ℝ) * Real.log n) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        refine sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp, hsp⟩ := mem_filter.mp hp
        exact factorialError_le_tail hn (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp)
          (Nat.sqrt_lt'.mp hsp)
      _ ≤ _ := by
        rw [← mul_sum, div_eq_mul_one_div ((n : ℝ) * Real.log n) (n.sqrt : ℝ)]
        exact mul_le_mul_of_nonneg_left (prime_tail_le hs (Nat.sqrt_le_self n)) (by positivity)

private lemma mul_logMass_eq (n : ℕ) :
    (n : ℝ) * logMass n = Real.log (n.factorial : ℝ) + Chebyshev.theta (n : ℝ) +
      ∑ p ∈ primesLE n, factorialError n p := by
  rw [logMass, mul_sum, log_factorial_eq_prime_sum, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ by unfold factorialError; ring

private lemma log_le_mul_sqrt {x : ℝ} (hx : 65536 ≤ x) : Real.log x ≤ 0.044 * Real.sqrt x := by
  have hlog : Real.log 65536 = 16 * Real.log 2 := by
    rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]
    norm_num
  have hexp : Real.exp 2 ≤ (65536 : ℝ) := by
    rw [← Real.le_log_iff_exp_le (by norm_num), hlog]
    linarith [Real.log_two_gt_d9]
  have h := Real.log_div_sqrt_antitoneOn hexp (hexp.trans hx) hx
  change Real.log x / Real.sqrt x ≤ Real.log 65536 / Real.sqrt 65536 at h
  rw [hlog, show Real.sqrt (65536 : ℝ) = 256 by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num] at h
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by linarith))).1
  exact h.trans (by linarith [Real.log_two_lt_d9])

/-- For cutoffs at least `65536`, the logarithmic sieve mass lies between
`log (n + 1) - 1` and `log n + 0.22`. -/
public lemma logMass_bounds (n : ℕ) (hn : 65536 ≤ n) :
    Real.log (n + 1 : ℝ) - 1 ≤ logMass n ∧ logMass n ≤ Real.log n + 0.22 := by
  have hn' : (65536 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  constructor
  · apply (mul_le_mul_iff_right₀ hn₀).1
    linarith only [(log_factorial_bounds n).1, log_factorial_le_mass n]
  · have hfact : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n - n + (Real.log n + 1) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [log_factorial_succ, Nat.cast_succ]
        linarith only [(log_factorial_bounds m).2]
    have htheta := (MetaMathlibExt.ExplicitPrimeEstimates.theta_bounds_of_65536_le n hn').1
    have hs256 : 256 ≤ n.sqrt := Nat.le_sqrt'.2 (by norm_num; exact hn)
    have hs256' : (256 : ℝ) ≤ n.sqrt := by exact_mod_cast hs256
    have hs₀ : (0 : ℝ) < (n.sqrt : ℝ) := by linarith
    have hsq : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    have hsq' : (n : ℝ) < ((n.sqrt : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' n
    have hs_le : (n.sqrt : ℝ) ≤ Real.sqrt n := (Real.le_sqrt hs₀.le hn₀.le).2 hsq
    have hs_lt : Real.sqrt n < (n.sqrt : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).2 hsq'
    have hlog := log_le_mul_sqrt hn'
    have hsquare := Real.sq_sqrt hn₀.le
    have hsmall : (n.sqrt : ℝ) * Real.log n ≤ 0.044 * n := calc
      _ ≤ Real.sqrt n * Real.log n := mul_le_mul_of_nonneg_right hs_le (Real.log_natCast_nonneg n)
      _ ≤ Real.sqrt n * (0.044 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
      _ = _ := by nlinarith only [hsquare]
    have hlarge : (n : ℝ) * Real.log n / (n.sqrt : ℝ) ≤ 0.045 * n := by
      have hlog' : Real.log n ≤ 0.045 * (n.sqrt : ℝ) := by
        linarith only [hs256', hs_lt, hlog]
      exact (div_le_iff₀ hs₀).2 (by nlinarith only [mul_le_mul_of_nonneg_left hlog' hn₀.le])
    have hfactError : Real.log n + 1 ≤ 0.001 * n := by
      have hroot := mul_le_mul_of_nonneg_right (hs256'.trans hs_le) (Real.sqrt_nonneg n)
      nlinarith only [hroot, hn', hlog, hsquare]
    apply (mul_le_mul_iff_right₀ hn₀).1
    rw [mul_logMass_eq]
    linarith only [hfact, htheta, hsmall, hlarge, hfactError,
      sum_factorialError_le n (by omega) (by omega), hn₀]

end Nat.SquareInterval
