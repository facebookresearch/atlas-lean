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
public import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMulLogLog
public import MathlibExt.NumberTheory.RobinKanekoLagariasHarmonicExtensionMulLogDivSqLtDeriv
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Chebyshev
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities

/-!
# A bound for a product over the first primes with one omitted

This module proves `MetaMathlibExt.prod_succ_div_prime_lt_bound`.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology Real Finset
open scoped ArithmeticFunction.vonMangoldt

section Helpers

private noncomputable def weightedPrimes (n : ℕ) : ℝ :=
  ∑ p ∈ n.primesLE, log p / (p : ℝ)

private noncomputable def reciprocalPrimes (n : ℕ) : ℝ :=
  ∑ p ∈ n.primesLE, 1 / (p : ℝ)

private lemma log_four_le : log 4 ≤ (7 / 5 : ℝ) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  linarith [log_two_lt_d9]

private lemma log_increment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - a / b ≤ log b - log a ∧ log b - log a ≤ b / a - 1 := by
  have hl := one_sub_inv_le_log_of_pos (div_pos hb ha)
  have hu := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne', inv_div] at hl
  exact ⟨hl, by rwa [log_div hb.ne' ha.ne'] at hu⟩

private lemma log_div_mul_pred_le {x : ℝ} (hx : 1 < x) :
    log x / (x * (x - 1)) ≤ 2 / sqrt (x - 1) - 2 / sqrt x := by
  have hx₀ : 0 < x := by linarith
  have hs : 0 < sqrt (x - 1) := sqrt_pos.2 (by linarith)
  have ht : 0 < sqrt x := sqrt_pos.2 hx₀
  have hst : sqrt (x - 1) ≤ sqrt x := sqrt_le_sqrt (by linarith)
  have hss := sq_sqrt (show 0 ≤ x - 1 by linarith)
  have htt := sq_sqrt hx₀.le
  have hlog := log_lt_half_sub_inv (show 1 < sqrt x by
    rw [← sqrt_one]
    exact sqrt_lt_sqrt zero_le_one hx)
  rw [log_sqrt hx₀.le] at hlog
  have hh : log x * sqrt x ≤ x - 1 := by
    have hm := mul_le_mul_of_nonneg_right (show log x ≤ sqrt x - (sqrt x)⁻¹ by linarith) ht.le
    rw [sub_mul, inv_mul_cancel₀ ht.ne'] at hm
    nlinarith
  have hx₁ : 0 < x - 1 := sub_pos.mpr hx
  calc
    _ ≤ 1 / (x * sqrt x) := by
      rw [div_le_div_iff₀ (mul_pos hx₀ hx₁) (mul_pos hx₀ ht)]
      nlinarith [mul_le_mul_of_nonneg_right hh hx₀.le]
    _ = (1 / x) / sqrt x := by rw [div_div]
    _ ≤ (2 * (sqrt x - sqrt (x - 1)) / sqrt (x - 1)) / sqrt x := by
      apply div_le_div_of_nonneg_right _ ht.le
      rw [div_le_div_iff₀ hx₀ hs]
      have h1 : (sqrt x - sqrt (x - 1)) * (sqrt x + sqrt (x - 1)) = 1 := by
        nlinarith
      have h2 : sqrt (x - 1) * (sqrt x + sqrt (x - 1)) ≤ 2 * x := by
        nlinarith [mul_le_mul_of_nonneg_right hst ht.le]
      have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hst)
      nlinarith [show (sqrt x - sqrt (x - 1)) *
        (sqrt (x - 1) * (sqrt x + sqrt (x - 1))) = sqrt (x - 1) by
          rw [mul_left_comm, h1, mul_one]]
    _ = _ := by field_simp

private lemma prime_power_weight_bound (n : ℕ) (hn : 3 ≤ n) :
    (∑ p ∈ n.primesLE, log p / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 7 / 4 := by
  have hbound (m : ℕ) (hm : 3 ≤ m) :
      (∑ p ∈ Ioc 1 m, log p / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 7 / 4 - 2 / sqrt m := by
    induction m, hm using Nat.le_induction with
    | base =>
      have hset : Ioc 1 3 = ({2, 3} : Finset ℕ) := by decide
      have hs : (12 / 7 : ℝ) ≤ sqrt 3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) < 12 / 7) hs
      have hlog := (log_le_log (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (3 : ℝ) ≤ 4)).trans log_four_le
      rw [hset]
      norm_num [sum_insert, sum_singleton] at h ⊢
      linarith [log_two_lt_d9]
    | succ m hm ih =>
      rw [sum_Ioc_succ_top (by omega : 1 ≤ m), Nat.cast_add, Nat.cast_one]
      have hm₀ : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have h := log_div_mul_pred_le (x := (m : ℝ) + 1) (by linarith)
      simp only [add_sub_cancel_right] at h ⊢
      linarith
  calc
    _ ≤ ∑ p ∈ Ioc 1 n, log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_lt, Nat.le_of_mem_primesLE hp⟩
      · intro p hp _
        have h : (1 : ℝ) < p := by exact_mod_cast (mem_Ioc.mp hp).1
        exact div_nonneg (log_nonneg h.le) (by positivity)
    _ ≤ _ := (hbound n hn).trans (sub_le_self _ (by positivity))

-- Group the Mangoldt sum by prime base and exponent, then bound the higher powers geometrically.
private lemma mangoldt_weight_bound (n : ℕ) (hn : 3 ≤ n) :
    (∑ m ∈ Ioc 0 n, Λ m / (m : ℝ)) ≤ weightedPrimes n + 7 / 4 := by
  let K := ⌊log (n : ℝ) / log 2⌋₊
  have hn₀ : (0 : ℝ) ≤ n := by positivity
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hK : 1 ≤ K := by
    rw [Nat.one_le_floor_iff, one_le_div (log_pos one_lt_two)]
    exact log_le_log two_pos (by exact_mod_cast (by omega : 2 ≤ n))
  have hsum := Chebyshev.sum_PrimePow_eq_sum_sum (fun m : ℕ ↦ Λ m / (m : ℝ)) hn₀
  rw [Nat.floor_natCast] at hsum
  have hfilter :
      (∑ m ∈ Ioc 0 n with IsPrimePow m, Λ m / (m : ℝ)) = ∑ m ∈ Ioc 0 n, Λ m / (m : ℝ) :=
    sum_filter_of_ne fun m _ hm ↦
      ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (div_ne_zero_iff.mp hm).1
  rw [← hfilter, hsum]
  change (∑ k ∈ Icc 1 K, ∑ p ∈ Ioc 0 ⌊(n : ℝ) ^ (1 / (k : ℝ))⌋₊ with p.Prime,
    Λ (p ^ k) / ((p ^ k : ℕ) : ℝ)) ≤ _
  rw [Icc_eq_cons_Ioc hK, sum_cons]
  have hfirst : (∑ p ∈ Ioc 0 ⌊(n : ℝ) ^ (1 / ((1 : ℕ) : ℝ))⌋₊ with p.Prime,
      Λ (p ^ (1 : ℕ)) / ((p ^ (1 : ℕ) : ℕ) : ℝ)) = weightedPrimes n := by
    simp only [Nat.cast_one, div_one, rpow_one, Nat.floor_natCast, pow_one, weightedPrimes,
      Nat.primesLE_eq_filter_Ioc_zero]
    exact sum_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [hfirst]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ k ∈ Ioc 1 K, ∑ p ∈ n.primesLE, log p * (1 / (p : ℝ)) ^ k := by
      apply sum_le_sum
      intro k hk
      have hk₁ : 1 ≤ k := (mem_Ioc.mp hk).1.le
      calc
        _ = ∑ p ∈ Ioc 0 ⌊(n : ℝ) ^ (1 / (k : ℝ))⌋₊ with p.Prime,
            log p * (1 / (p : ℝ)) ^ k := by
          apply sum_congr rfl
          intro p hp
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
            ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2,
            Nat.cast_pow, div_pow, one_pow, div_eq_mul_one_div]
        _ ≤ _ := by
          rw [Nat.primesLE_eq_filter_Ioc_zero]
          apply sum_le_sum_of_subset_of_nonneg
          · apply filter_subset_filter
            apply Ioc_subset_Ioc_right
            apply Nat.floor_le_of_le
            calc
              _ ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hn₁
                ((div_le_one (by positivity : (0 : ℝ) < k)).mpr (by exact_mod_cast hk₁))
              _ = n := rpow_one _
          · intro p hp _
            have h := (mem_filter.mp hp).2.one_lt
            exact mul_nonneg (log_nonneg (by exact_mod_cast h.le)) (by positivity)
    _ = ∑ p ∈ n.primesLE, log p * ∑ k ∈ Ioc 1 K, (1 / (p : ℝ)) ^ k := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ p ∈ n.primesLE, log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
      apply sum_le_sum
      intro p hp
      have hpr : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
      have hI : Ioc 1 K = Ico 2 (K + 1) := by
        ext a
        simp only [mem_Ioc, mem_Ico]
        omega
      rw [hI]
      calc
        _ ≤ log p * ((1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (geom_sum_Ico_le_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr hpr))
            (log_nonneg hpr.le)
        _ = _ := by
          have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp
    _ ≤ _ := prime_power_weight_bound n hn

private lemma factorial_mangoldt (n : ℕ) :
    log (n.factorial : ℝ) = ∑ m ∈ Ioc 0 n, Λ m * ((n / m : ℕ) : ℝ) := by
  rw [← sum_log_eq_log_factorial]
  have h (m : ℕ) : log (m : ℝ) = (ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta) m := by
    rw [ArithmeticFunction.vonMangoldt_mul_zeta]
    exact (ArithmeticFunction.log_apply).symm
  simp_rw [h]
  exact ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum _ n

-- Compare the weighted sums with the factorial identity using the floor error in each term.
private lemma weighted_primes_bounds (n : ℕ) (hn : 14 ≤ n) :
    0 ≤ weightedPrimes n - log n + 11 / 4 ∧
      weightedPrimes n - log n + 11 / 4 ≤ 7 / 2 := by
  have hn₀ : (0 : ℝ) < n := by positivity
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hfact₀ : (0 : ℝ) < n.factorial := by positivity
  have hfactlo : (n : ℝ) * log n - n ≤ log n.factorial := by
    have h := log_le_log (div_pos (pow_pos hn₀ n) hfact₀)
      (pow_div_factorial_le_exp (n : ℝ) hn₀.le n)
    rw [log_div (pow_ne_zero n hn₀.ne') hfact₀.ne', log_pow, log_exp] at h
    linarith
  have hfacthi : log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + (3 / 10) * n := by
    have h := sum_log_le hn₁
    rw [Nat.floor_natCast, sum_log_eq_log_factorial] at h
    have h₁ := (log_increment (a := 14) (b := n) (by norm_num) hn₀).2
    have h₂ : log 14 ≤ 14 / 5 := by
      have h₂ := log_le_log (by norm_num : (0 : ℝ) < 14) (by norm_num : (14 : ℝ) ≤ 16)
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at h₂
      norm_num at h₂
      linarith [log_two_lt_d9]
    have h₃ : (14 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hfloor (m : ℕ) (hm : 0 < m) :
      ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m ∧ (n : ℝ) / m - 1 ≤ ((n / m : ℕ) : ℝ) := by
    have hm₀ : (0 : ℝ) < m := by positivity
    have h : ((n / m : ℕ) : ℝ) = (⌊(n : ℝ) / m⌋₊ : ℝ) := by
      rw [Nat.floor_div_natCast, Nat.floor_natCast]
    rw [h]
    exact ⟨Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one ((n : ℝ) / m)]⟩
  have hlo : log (n.factorial : ℝ) ≤ (n : ℝ) * (weightedPrimes n + 7 / 4) := by
    calc
      _ ≤ ∑ m ∈ Ioc 0 n, Λ m * ((n : ℝ) / m) := by
        rw [factorial_mangoldt]
        exact sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
          (hfloor m (mem_Ioc.mp hm).1).1 ArithmeticFunction.vonMangoldt_nonneg
      _ = (n : ℝ) * ∑ m ∈ Ioc 0 n, Λ m / (m : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mangoldt_weight_bound n (by omega)) hn₀.le
  have htheta : (∑ p ∈ n.primesLE, log p) ≤ (7 / 5 : ℝ) * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact (Chebyshev.theta_le_log4_mul_x hn₀.le).trans
      (mul_le_mul_of_nonneg_right log_four_le hn₀.le)
  have hhi : (n : ℝ) * weightedPrimes n - ∑ p ∈ n.primesLE, log p ≤ log n.factorial := by
    rw [weightedPrimes, mul_sum, ← sum_sub_distrib, factorial_mangoldt]
    calc
      _ ≤ ∑ p ∈ n.primesLE, Λ p * ((n / p : ℕ) : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hpr := Nat.prime_of_mem_primesLE hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
        calc
          _ = log p * ((n : ℝ) / p - 1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor p hpr.pos).2
            (log_nonneg (by exact_mod_cast hpr.one_le))
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
        · intro p _ _
          exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  constructor
  · apply nonneg_of_mul_nonneg_right _ hn₀
    linarith
  · apply le_of_mul_le_mul_left _ hn₀
    linarith

private noncomputable def reciprocalRemainder (n : ℕ) : ℝ :=
  reciprocalPrimes n - log (log n)

private noncomputable def weightedRemainder (n : ℕ) : ℝ :=
  weightedPrimes n - log n + 11 / 4

private noncomputable def invLog (n : ℕ) : ℝ := (log (n : ℝ))⁻¹

private lemma prime_sum_succ (f : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ (n + 1).primesLE, f p) =
      (∑ p ∈ n.primesLE, f p) + if (n + 1).Prime then f (n + 1) else 0 := by
  simp only [Nat.primesLE_eq_filter_range]
  rw [range_add_one (n := n + 1), filter_insert]
  split_ifs
  · simp [add_comm]
  · rw [add_zero]

-- Discrete partial summation leaves a logarithmic increment error between two endpoint slopes.
private lemma reciprocal_step (n : ℕ) (hn : 14 ≤ n) :
    let D := invLog n - invLog (n + 1)
    let Q := fun m ↦ reciprocalRemainder m - weightedRemainder m * invLog m
    0 ≤ D ∧ -(1 / 4) * D ≤ Q (n + 1) - Q n ∧ Q (n + 1) - Q n ≤ (7 / 2) * D := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn₄ : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hn₀ := zero_lt_one.trans hn₁
  let a := log (n : ℝ)
  let b := log ((n + 1 : ℕ) : ℝ)
  have ha : 0 < a := log_pos hn₁
  have hb : 0 < b := log_pos (by push_cast; linarith)
  have hab : a ≤ b := log_le_log hn₀ (by exact_mod_cast Nat.le_succ n)
  have hd : 0 ≤ a⁻¹ - b⁻¹ := sub_nonneg.mpr (inv_anti₀ ha hab)
  have hinc := log_increment ha hb
  have hstep : b - a ≤ 1 / 4 := by
    have hh := (log_increment hn₀ (show (0 : ℝ) < (n + 1 : ℕ) by positivity)).2
    have he : (((n + 1 : ℕ) : ℝ) / n - 1) = 1 / n := by
      push_cast
      field_simp
      ring
    rw [he] at hh
    exact hh.trans (one_div_le_one_div_of_le (by norm_num) hn₄)
  have hdlo : 0 ≤ log b - log a - (b - a) * b⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hb.ne', ← div_eq_mul_inv]
    linarith [hinc.1]
  have hdhi : log b - log a - (b - a) * b⁻¹ ≤ (1 / 4) * (a⁻¹ - b⁻¹) := by
    calc
      _ ≤ (b - a) * (a⁻¹ - b⁻¹) := by
        rw [mul_sub]
        have he : (b - a) * a⁻¹ = b / a - 1 := by
          rw [sub_mul, mul_inv_cancel₀ ha.ne', div_eq_mul_inv]
        linarith [hinc.2]
      _ ≤ _ := mul_le_mul_of_nonneg_right hstep hd
  have hh : reciprocalPrimes (n + 1) - reciprocalPrimes n =
      (weightedPrimes (n + 1) - weightedPrimes n) * b⁻¹ := by
    simp only [reciprocalPrimes, weightedPrimes, prime_sum_succ, add_sub_cancel_left]
    split_ifs
    · change _ = (b / _) * b⁻¹
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ hb.ne']
    · simp
  have hE := weighted_primes_bounds n hn
  change 0 ≤ weightedRemainder n ∧ weightedRemainder n ≤ 7 / 2 at hE
  intro D Q
  change 0 ≤ a⁻¹ - b⁻¹ ∧ _ ∧ _
  have hQ : Q (n + 1) - Q n =
      weightedRemainder n * (a⁻¹ - b⁻¹) - (log b - log a - (b - a) * b⁻¹) := by
    dsimp only [Q, reciprocalRemainder, weightedRemainder, invLog]
    change (reciprocalPrimes (n + 1) - log b - (weightedPrimes (n + 1) - b + _) * b⁻¹) -
      (reciprocalPrimes n - log a - (weightedPrimes n - a + _) * a⁻¹) = _
    linear_combination hh
  rw [hQ]
  change _ ∧ -(1 / 4) * (a⁻¹ - b⁻¹) ≤ _ ∧ _ ≤ (7 / 2) * (a⁻¹ - b⁻¹)
  exact ⟨hd, by linarith [mul_nonneg hE.1 hd], by linarith [mul_le_mul_of_nonneg_right hE.2 hd]⟩

private lemma reciprocal_primes_le (n : ℕ) (hn : 14 ≤ n) :
    reciprocalPrimes n ≤ log (log n) + meisselMertensConstant + (15 / 4) / log n := by
  -- These corrections give monotone lower and upper bounds with the same limiting remainder.
  let Q (m : ℕ) := reciprocalRemainder m - (weightedRemainder m + 1 / 4) * invLog m
  let T (m : ℕ) := reciprocalRemainder m - (weightedRemainder m - 7 / 2) * invLog m
  let Qshift (i : ℕ) := Q (i + 14)
  let Tshift (i : ℕ) := T (i + 14)
  have hQ : Monotone Qshift := by
    apply monotone_nat_of_le_succ
    intro i
    have hh := (reciprocal_step (i + 14) (by omega)).2.1
    change Q (i + 14) ≤ Q ((i + 14) + 1)
    dsimp only [Q]
    simp only [add_mul]
    dsimp only at hh
    linarith only [hh]
  have hT : Antitone Tshift := by
    apply antitone_nat_of_succ_le
    intro i
    have hh := (reciprocal_step (i + 14) (by omega)).2.2
    change T ((i + 14) + 1) ≤ T (i + 14)
    dsimp only [T]
    simp only [sub_mul]
    dsimp only at hh
    linarith only [hh]
  have hw (m : ℕ) (hm : 14 ≤ m) : 0 ≤ invLog m :=
    inv_nonneg.mpr (log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
  have hQT (i : ℕ) : Qshift i ≤ Tshift i := by
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_right (by linarith) (hw _ (by omega))
  have hQlim : Tendsto Qshift atTop (𝓝 (⨆ i, Qshift i)) :=
    tendsto_atTop_ciSup hQ ⟨Tshift 0, by
      rintro _ ⟨i, rfl⟩
      exact (hQT i).trans (hT (Nat.zero_le i))⟩
  have hwlim : Tendsto invLog atTop (𝓝 0) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hcorrection : Tendsto (fun m ↦ (weightedRemainder m + 1 / 4) * invLog m) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (by simpa using hwlim.const_mul (15 / 4 : ℝ))
    filter_upwards [eventually_ge_atTop 14] with m hm
    have h := weighted_primes_bounds m hm
    change 0 ≤ weightedRemainder m ∧ weightedRemainder m ≤ 7 / 2 at h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [h.1]) (hw m hm))]
    exact mul_le_mul_of_nonneg_right (by linarith [h.2]) (hw m hm)
  have hRlim : Tendsto reciprocalRemainder atTop (𝓝 (⨆ i, Qshift i)) := by
    have h := ((tendsto_add_atTop_iff_nat 14).mp hQlim).add hcorrection
    rw [add_zero] at h
    refine h.congr fun m ↦ ?_
    dsimp [Q]
    ring
  have hB : meisselMertensConstant = ⨆ i, Qshift i := by
    unfold meisselMertensConstant
    have he : reciprocalRemainder = fun m ↦
        (∑ p ∈ (range (m + 1)).filter Nat.Prime, 1 / (p : ℝ)) - log (log m) := by
      funext m
      simp only [reciprocalRemainder, reciprocalPrimes, Nat.primesLE_eq_filter_range]
    rw [← he]
    exact hRlim.limUnder_eq
  have hnQ := hQ.ge_of_tendsto hQlim (n - 14)
  change Q (n - 14 + 14) ≤ _ at hnQ
  rw [Nat.sub_add_cancel hn, ← hB] at hnQ
  have h := (weighted_primes_bounds n hn).2
  change weightedRemainder n ≤ 7 / 2 at h
  have hcor := mul_le_mul_of_nonneg_right
    (show weightedRemainder n + 1 / 4 ≤ 15 / 4 by linarith) (hw n hn)
  change reciprocalRemainder n - (weightedRemainder n + 1 / 4) * invLog n ≤ _ at hnQ
  rw [div_eq_mul_inv]
  change reciprocalPrimes n ≤ log (log n) + meisselMertensConstant + (15 / 4) * invLog n
  change reciprocalPrimes n - log (log n) - (weightedRemainder n + 1 / 4) * invLog n ≤
    meisselMertensConstant at hnQ
  linarith

private lemma sum_first_prime_reciprocals (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (∑ i ∈ Icc 1 n, (1 : ℝ) / Nat.nth Nat.Prime (i - 1)) ≤
      reciprocalPrimes ⌊x⌋₊ + (n : ℝ) / x := by
  let p (i : ℕ) := Nat.nth Nat.Prime (i - 1)
  let S := (Icc 1 n).image p
  have hinj : Set.InjOn p (Icc 1 n : Finset ℕ) := by
    intro a ha b hb hab
    simp only [coe_Icc, Set.mem_Icc] at ha hb
    have h := Nat.nth_injective Nat.infinite_setOfPred_prime hab
    omega
  have hcard : S.card = n := by rw [card_image_of_injOn hinj, Nat.card_Icc]; omega
  rw [← sum_image (f := fun q : ℕ ↦ (1 : ℝ) / q) hinj]
  change (∑ q ∈ S, (1 : ℝ) / q) ≤ _
  -- Primes above the cutoff each contribute at most its reciprocal.
  rw [← sum_filter_add_sum_filter_not (p := fun q : ℕ ↦ q ≤ ⌊x⌋₊)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hi, hle⟩ := mem_filter.mp hq
      obtain ⟨i, _, rfl⟩ := mem_image.mp hi
      exact Nat.mem_primesLE.mpr ⟨hle, Nat.prime_nth_prime _⟩
    · intro q _ _
      positivity
  · calc
      _ ≤ ∑ _ ∈ S.filter (fun q : ℕ ↦ ¬ q ≤ ⌊x⌋₊), 1 / x := by
        apply sum_le_sum
        intro q hq
        have hqx := Nat.lt_of_floor_lt (lt_of_not_ge (mem_filter.mp hq).2)
        exact one_div_le_one_div_of_le hx hqx.le
      _ ≤ ∑ _ ∈ S, 1 / x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intros
        positivity)
      _ = _ := by simp [hcard, div_eq_mul_inv]

private lemma first_prime_reciprocals_lt (n : ℕ) (hn : 7 ≤ n) :
    let A := log (n : ℝ) + log (log n)
    let U := (n : ℝ) * A
    let L := (n : ℝ) * (A - 1)
    0 < log U ∧
      (∑ i ∈ Icc 1 n, (1 : ℝ) / Nat.nth Nat.Prime (i - 1)) <
        log (log U) + meisselMertensConstant + 5 / log L := by
  intro A U L
  let u := log (n : ℝ)
  have hn₇ : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hu : (7 / 4 : ℝ) ≤ u := by
    have h₁ := log_le_log (by norm_num : (0 : ℝ) < 7) hn₇
    have h₂ := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 4)
    rw [show (7 : ℝ) = (7 / 4) * 2 ^ 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow] at h₁
    norm_num at h₂
    linarith [log_two_gt_d9]
  have hu₀ : 0 < u := by linarith
  have hA : 2 ≤ A := by
    have h₁ := (log_le_log (by norm_num : (0 : ℝ) < 7 / 4) hu)
    have h₂ := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 4)
    norm_num at h₂
    change 2 ≤ u + log u
    linarith
  have hU : 14 ≤ U := by
    dsimp only [U]
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 7 by linarith) (show 0 ≤ A - 2 by linarith)]
  have hL : 1 < L := by
    dsimp only [L]
    nlinarith [mul_nonneg hn₀.le (show 0 ≤ A - 2 by linarith)]
  have hb : log L < (5 / 4) * A := by
    have hlogu := (log_increment (a := 2) two_pos hu₀).2
    have hhalf : log u ≤ u / 2 := by linarith [log_two_lt_d9]
    have hAA : 0 < A - 1 := by linarith
    have hdiv : (A - 1) / u < 3 / 2 := by
      rw [div_lt_iff₀ hu₀]
      change u + log u - 1 < _
      linarith
    have hh := log_le_sub_one_of_pos (div_pos hAA hu₀)
    rw [log_div hAA.ne' hu₀.ne'] at hh
    have hlogL : log L = u + log (A - 1) := log_mul hn₀.ne' hAA.ne'
    change log L < (5 / 4) * (u + log u)
    change 2 ≤ u + log u at hA
    linarith
  let m := ⌊U⌋₊
  have hm : 14 ≤ m := Nat.le_floor (by exact_mod_cast hU)
  have hmL : L ≤ (m : ℝ) := by
    have h := Nat.lt_floor_add_one U
    have he : U - L = n := by dsimp [U, L]; ring
    change U < (m : ℝ) + 1 at h
    linarith
  have hmU : (m : ℝ) ≤ U := Nat.floor_le (by linarith)
  have hlogL := log_pos hL
  have hlogm : 0 < log (m : ℝ) := log_pos (by linarith)
  have hlogU : 0 < log U := log_pos (by linarith)
  have hlog₁ := log_le_log (by linarith : 0 < L) hmL
  have hlog₂ := log_le_log (by linarith : (0 : ℝ) < m) hmU
  have htail : (n : ℝ) / U < (5 / 4) / log L := by
    have hA₀ : 0 < A := by linarith
    rw [show (n : ℝ) / U = 1 / A by dsimp only [U]; field_simp]
    rw [div_lt_div_iff₀ hA₀ hlogL]
    linarith
  refine ⟨hlogU, ?_⟩
  calc
    _ ≤ reciprocalPrimes m + (n : ℝ) / U := sum_first_prime_reciprocals n (by linarith)
    _ ≤ log (log U) + meisselMertensConstant + (15 / 4) / log L + (n : ℝ) / U := by
      refine add_le_add ((reciprocal_primes_le m hm).trans ?_) le_rfl
      exact add_le_add (add_le_add (log_le_log hlogm hlog₂) le_rfl)
        (div_le_div_of_nonneg_left (by norm_num) hlogL hlog₁)
    _ < _ := by
      have he : (15 / 4 : ℝ) / log L + (5 / 4) / log L = 5 / log L := by ring
      linarith

end Helpers

/-- **Explicit bound for a product over the first primes with one prime omitted.** Let $p_\ell$ be
the $\ell$-th prime ($p_1 = 2$), $\log$ the natural logarithm and $B$ the Meissel–Mertens constant.
For natural numbers $k \ge 6$ and $j$ with $1 \le j \le k + 1$, put
$U = (k+1)(\log(k+1) + \log \log(k+1))$ and $L = (k+1)(\log(k+1) + \log \log(k+1) - 1)$. Then

$$\prod_{1 \le \ell \le k+1,\ \ell \ne j} \frac{p_\ell + 1}{p_\ell} <
\log U \cdot \exp\Bigl(B - \frac{1}{p_j} + \frac{5}{\log L}\Bigr).$$

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Lemma 3
(`integers-2026-A86-lem-3`). -/
public theorem prod_succ_div_prime_lt_bound (k j : ℕ) (hk : 6 ≤ k) (hj : 1 ≤ j)
    (hjk : j ≤ k + 1) :
    ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
        ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) + 1) / Nat.nth Nat.Prime (ℓ - 1) <
      log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        exp (meisselMertensConstant - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ) +
          5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1)))
    := by
  let p (i : ℕ) : ℝ := Nat.nth Nat.Prime (i - 1)
  let S := Icc 1 (k + 1)
  let U := (k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))
  let L := (k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1)
  have hjS : j ∈ S := mem_Icc.mpr ⟨hj, hjk⟩
  have hp (i : ℕ) : 0 < p i := Nat.cast_pos.mpr (Nat.prime_nth_prime _).pos
  obtain ⟨hU, hsum⟩ := first_prime_reciprocals_lt (k + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hU hsum
  change 0 < log U at hU
  change (∑ i ∈ S, 1 / p i) < log (log U) + meisselMertensConstant + 5 / log L at hsum
  have hjdel := sum_erase_add _ (fun i ↦ 1 / p i) hjS
  change ∏ i ∈ S.erase j, (p i + 1) / p i <
    log U * exp (meisselMertensConstant - 1 / p j + 5 / log L)
  calc
    _ ≤ ∏ i ∈ S.erase j, exp (1 / p i) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (by linarith [hp i]) (hp i).le
      · intro i _
        have he : (p i + 1) / p i = 1 + 1 / p i := by rw [add_div, div_self (hp i).ne']
        rw [he]
        simpa only [add_comm] using add_one_le_exp (1 / p i)
    _ = exp (∑ i ∈ S.erase j, 1 / p i) := by rw [exp_sum]
    _ < exp (log (log U) + (meisselMertensConstant - 1 / p j + 5 / log L)) := by
      apply exp_lt_exp.mpr
      linarith
    _ = _ := by rw [exp_add, exp_log hU]

end

end MetaMathlibExt
