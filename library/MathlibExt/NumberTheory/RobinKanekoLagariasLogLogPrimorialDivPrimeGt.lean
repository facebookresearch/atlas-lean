/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.IntervalCases
import MathlibExt.NumberTheory.BonseInequality


/-!
# A lower bound for the double logarithm of a primorial quotient

For `99 ≤ k` and `1 ≤ j ≤ k + 1`,
`MetaMathlibExt.log_log_primorial_div_prime_gt` bounds the double logarithm
of the primorial of the `(k + 1)`-st prime divided by the `j`-th prime.
A count of residues coprime to 210 and Stirling's factorial bound give the
primorial estimate; a derivative comparison extends its initial value.
Bonse's inequality controls the logarithm of the omitted prime.

## Main results

* `MetaMathlibExt.log_log_primorial_div_prime_gt`

## References

Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Lemma 4
(`integers-2026-A86-lem-4`).
-/

namespace MetaMathlibExt

@[expose] public section

open Real

private lemma wheel_count (n : ℕ) :
    35 * Nat.count (fun i => i.Coprime 210) n ≤ 8 * n + 45 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 210
    · interval_cases n <;> decide +kernel
    · have hn' : 210 ≤ n := by omega
      have heq : n = 210 + (n - 210) := by omega
      rw [heq, Nat.count_add]
      have hshift : (fun i : ℕ => (210 + i).Coprime 210) =
          (fun i : ℕ => i.Coprime 210) := by
        funext i
        simp
      simp only [hshift]
      have hbase : Nat.count (fun i => i.Coprime 210) 210 = 48 := by decide +kernel
      rw [hbase]
      have h := ih (n - 210) (by omega)
      omega

private lemma prime_wheel (n : ℕ) :
    Nat.count Nat.Prime n ≤ Nat.count (fun i => i.Coprime 210) n + 4 := by
  have hcount (n : ℕ) : Nat.count Nat.Prime n ≤
      Nat.count (fun i => i.Coprime 210) n + Nat.count Nat.Prime (min n 8) := by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < 8
      · simp only [Nat.min_eq_left (by omega : n + 1 ≤ 8)]
        omega
      · have hn' : 8 ≤ n := by omega
        simp only [Nat.min_eq_right hn'] at ih
        simp only [Nat.min_eq_right (by omega : 8 ≤ n + 1)]
        rw [Nat.count_succ Nat.Prime n, Nat.count_succ (fun i => i.Coprime 210) n]
        by_cases hp : n.Prime
        · have hc : n.Coprime 210 := by
            apply hp.coprime_iff_not_dvd.mpr
            intro h
            have h210 : (210 : ℕ) = 2 * 3 * 5 * 7 := by norm_num
            rw [h210] at h
            rcases hp.dvd_mul.mp h with h | h
            · rcases hp.dvd_mul.mp h with h | h
              · rcases hp.dvd_mul.mp h with h | h
                · have := Nat.le_of_dvd (by norm_num : 0 < 2) h; omega
                · have := Nat.le_of_dvd (by norm_num : 0 < 3) h; omega
              · have := Nat.le_of_dvd (by norm_num : 0 < 5) h; omega
            · have := Nat.le_of_dvd (by norm_num : 0 < 7) h; omega
          simp only [hp, ite_true]
          split_ifs; omega
        · simp only [hp, ite_false]
          split_ifs <;> omega
  have h8 : Nat.count Nat.Prime 8 = 4 := by decide
  have h := hcount n
  have hle := Nat.count_monotone Nat.Prime (Nat.min_le_right n 8)
  omega

private lemma nth_lower (i : ℕ) :
    (35 / 8 : ℝ) * (i - 6 : ℝ) ≤ Nat.nth Nat.Prime i := by
  have h := wheel_count (Nat.nth Nat.Prime i)
  have h' := prime_wheel (Nat.nth Nat.Prime i)
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at h'
  have hi : 35 * i ≤ 8 * Nat.nth Nat.Prime i + 185 := by omega
  have hi' : (35 : ℝ) * i ≤ 8 * Nat.nth Nat.Prime i + 185 := by exact_mod_cast hi
  linarith


private lemma prime_product_eq (k : ℕ) :
    (∏ i ∈ Finset.range (k + 1), Nat.nth Nat.Prime i) = primorial (Nat.nth Nat.Prime k) := by
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hset : (Finset.range (k + 1)).image (Nat.nth Nat.Prime) =
      Nat.primesLE (Nat.nth Nat.Prime k) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega),
        Nat.prime_nth_prime i⟩
    · rintro ⟨hp, hprime⟩
      refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hprime⟩
      have hcount := Nat.count_monotone Nat.Prime hp
      rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hcount
      omega
  rw [primorial_eq_prod_primesLE, ← hset, Finset.prod_image]
  exact fun _ _ _ _ h => hinj h

private lemma prime_product_bound (n : ℕ) :
    (510510 : ℝ) * (35 / 8) ^ n * (n.factorial : ℝ) ≤
      (primorial (Nat.nth Nat.Prime (n + 6)) : ℝ) := by
  have hbase : (∏ i ∈ Finset.range 7, Nat.nth Nat.Prime i) = 510510 := by
    rw [prime_product_eq 6]
    have h17 : Nat.nth Nat.Prime 6 = 17 := by
      have h := Nat.nth_count (by decide : Nat.Prime 17)
      have hc : Nat.count Nat.Prime 17 = 6 := by decide
      rwa [hc] at h
    rw [h17]
    decide +kernel
  rw [← prime_product_eq]
  have he : n + 6 + 1 = 7 + n := by omega
  rw [he, Finset.prod_range_add, hbase, Nat.cast_mul]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  clear he
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_mul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ]
    have h := nth_lower (7 + n)
    push_cast at h
    have h' : (35 / 8 : ℝ) * (n + 1) ≤ Nat.nth Nat.Prime (7 + n) := by linarith
    calc
      _ = ((35 / 8 : ℝ) ^ n * (n.factorial : ℝ)) * ((35 / 8) * (n + 1)) := by ring
      _ ≤ _ := mul_le_mul ih h' (by positivity) (by positivity)


private lemma log251_upper : log (251 / 100 : ℝ) < 9203 / 10000 := by
  have he : (251 / 100 : ℝ) = 5 / 2 * (251 / 250) := by norm_num
  rw [he, log_mul (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 251 / 250)
  linarith [log_five_lt_d9, log_two_gt_d9]

private lemma log35_lower : (1.4755 : ℝ) < log (35 / 8) := by
  have he : (35 / 8 : ℝ) = (9 / 2) / (36 / 35) := by norm_num
  rw [he, log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
  have h9 : log (9 : ℝ) = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
    norm_num
  rw [h9]
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 36 / 35)
  linarith [log_three_gt_d9, log_two_lt_d9]

private lemma log_tangent_upper : log (9203 / 797 : ℝ) < 2.447 := by
  have ht : (9203 / 797 : ℝ) ≤ 12 * (981 / 1000) ^ 2 := by norm_num
  have h := log_le_log (by norm_num : (0 : ℝ) < 9203 / 797) ht
  rw [log_mul (by norm_num) (by norm_num), log_pow] at h
  have h12 : log (12 : ℝ) = log 3 + 2 * log 2 := by
    rw [show (12 : ℝ) = 3 * 2 ^ 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  rw [h12] at h
  have h981 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 981 / 1000)
  linarith [log_three_lt_d9, log_two_lt_d9]

private lemma log100_bounds : (4.6 : ℝ) < log 100 ∧ log 100 < 4.606 := by
  have he : log (100 : ℝ) = 2 * log 2 + 2 * log 5 := by
    rw [show (100 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    norm_num
  rw [he]
  constructor <;> linarith [log_two_gt_d9, log_five_gt_d9, log_two_lt_d9, log_five_lt_d9]

private lemma log500_bounds : (6.21 : ℝ) < log 500 ∧ log 500 < 25 / 4 := by
  have he : log (500 : ℝ) = 2 * log 2 + 3 * log 5 := by
    rw [show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    norm_num
  rw [he]
  constructor <;> linarith [log_two_gt_d9, log_five_gt_d9, log_two_lt_d9, log_five_lt_d9]

private lemma log1000_bounds : (6.9 : ℝ) < log 1000 ∧ log 1000 < 36 / 5 := by
  have he : log (1000 : ℝ) = 3 * log 2 + 3 * log 5 := by
    rw [show (1000 : ℝ) = 2 ^ 3 * 5 ^ 3 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    norm_num
  rw [he]
  constructor <;> linarith [log_two_gt_d9, log_five_gt_d9, log_two_lt_d9, log_five_lt_d9]

private lemma log_scaled_upper (y t : ℝ) (hy : 0 < y) (ht : 0 < t) :
    log y ≤ y / t - 1 + log t := by
  have h := log_le_sub_one_of_pos (div_pos hy ht)
  rw [log_div hy.ne' ht.ne'] at h
  linarith

private lemma log_sub_lower (x : ℝ) (hx : 7 < x) :
    log (x - 7) ≥ log x - 7 / (x - 7) := by
  have hx0 : 0 < x := by linarith
  have hx7 : 0 < x - 7 := by linarith
  have h := log_le_sub_one_of_pos (div_pos hx0 hx7)
  rw [log_div hx0.ne' hx7.ne'] at h
  have he : x / (x - 7) - 1 = 7 / (x - 7) := by field_simp; ring
  rw [he] at h
  linarith

private lemma derivative_positive (x : ℝ) (hx : 100 ≤ x) :
    0 < log (35 / 8) + log (x - 7) -
      (9203 / 10000) * (log x + log (log x) + 1 / log x) := by
  have hx0 : 0 < x := by linarith
  have hy := lt_of_lt_of_le log100_bounds.1 (log_le_log (by norm_num) hx)
  have hl := log_sub_lower x (by linarith)
  have hc := log35_lower
  have hx7 : 0 < x - 7 := by linarith
  by_cases h500 : x ≤ 500
  · have hyu : log x ≤ 25 / 4 :=
      (log_le_log hx0 h500).trans log500_bounds.2.le
    have hs := log_scaled_upper (log x) (25 / 4) (by linarith) (by norm_num)
    have ht : log (25 / 4 : ℝ) < 1.833 := by
      rw [log_div (by norm_num) (by norm_num),
        show log (25 : ℝ) = 2 * log 5 by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, log_pow]; norm_num,
        log_four_eq]
      linarith [log_five_lt_d9, log_two_gt_d9]
    have hd : 1 / log x ≤ 2010 / 9203 := by
      apply (div_le_iff₀ (by linarith)).2
      nlinarith
    have he : 7 / (x - 7) ≤ 7 / 93 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith
    nlinarith
  · by_cases h1000 : x ≤ 1000
    · have hy500 := lt_of_lt_of_le log500_bounds.1
        (log_le_log (by norm_num) (by linarith : (500 : ℝ) ≤ x))
      have hyu : log x ≤ 36 / 5 :=
        (log_le_log hx0 h1000).trans log1000_bounds.2.le
      have hs := log_scaled_upper (log x) (36 / 5) (by linarith) (by norm_num)
      have ht : log (36 / 5 : ℝ) < 1.975 := by
        rw [log_div (by norm_num) (by norm_num),
          show log (36 : ℝ) = 2 * log 2 + 2 * log 3 by
            rw [show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num,
              log_mul (by norm_num) (by norm_num), log_pow, log_pow]; norm_num]
        linarith [log_two_lt_d9, log_three_lt_d9, log_five_gt_d9]
      have hd : 1 / log x ≤ 1490 / 9203 := by
        apply (div_le_iff₀ (by linarith)).2
        nlinarith
      have he : 7 / (x - 7) ≤ 7 / 493 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        linarith
      nlinarith
    · have hy1000 := lt_of_lt_of_le log1000_bounds.1
        (log_le_log (by norm_num) (by linarith : (1000 : ℝ) ≤ x))
      have hs := log_scaled_upper (log x) (9203 / 797) (by linarith) (by norm_num)
      have ht := log_tangent_upper
      have hd : 1 / log x ≤ 1340 / 9203 := by
        apply (div_le_iff₀ (by linarith)).2
        nlinarith
      have he : 7 / (x - 7) ≤ 7 / 993 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        linarith
      nlinarith


private lemma comparison_base :
    0 < (100 - 7 : ℝ) * (log (35 / 8 * (100 - 7)) - 1) + log 510510 -
      (9203 / 10000) * 100 * (log 100 + log (log 100) - 1) := by
  have h405 : (6 : ℝ) < log 405 := by
    rw [show (405 : ℝ) = 3 ^ 4 * 5 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
    linarith [log_three_gt_d9, log_five_gt_d9]
  have ha := h405.trans_le (log_le_log (by norm_num : (0 : ℝ) < 405)
    (by norm_num : (405 : ℝ) ≤ 35 / 8 * (100 - 7)))
  have hb : (13 : ℝ) < log 510510 := by
    have h500000 : (13 : ℝ) < log 500000 := by
      rw [show (500000 : ℝ) = 2 ^ 5 * 5 ^ 6 by norm_num,
        log_mul (by norm_num) (by norm_num), log_pow, log_pow]
      norm_num
      linarith [log_two_gt_d9, log_five_gt_d9]
    exact h500000.trans_le (log_le_log (by norm_num) (by norm_num))
  have ht : log (24 / 5 : ℝ) < 1.569 := by
    rw [log_div (by norm_num) (by norm_num),
      show log (24 : ℝ) = 3 * log 2 + log 3 by
        rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num,
          log_mul (by norm_num) (by norm_num), log_pow]; norm_num]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_gt_d9]
  have hl : log (log (100 : ℝ)) < 1.569 := by
    refine lt_of_le_of_lt (log_le_log (by linarith [log100_bounds.1]) ?_) ht
    linarith [log100_bounds.2]
  nlinarith [log100_bounds.2]

private lemma comparison_deriv (x : ℝ) (hx : 100 ≤ x) :
    HasDerivAt (fun y : ℝ => (y - 7) * (log (35 / 8 * (y - 7)) - 1) + log 510510 -
      (9203 / 10000) * y * (log y + log (log y) - 1))
      (log (35 / 8) + log (x - 7) -
        (9203 / 10000) * (log x + log (log x) + 1 / log x)) x := by
  have hx0 : 0 < x := by linarith
  have hx7 : 0 < x - 7 := by linarith
  have hlx : 0 < log x := log_pos (by linarith)
  have hinner := (((hasDerivAt_id x).sub_const 7).const_mul (35 / 8)).log
    (by dsimp; positivity)
  have h := (((hasDerivAt_id x).sub_const 7).mul (hinner.sub_const 1)).add_const (log 510510)
  have h' := ((hasDerivAt_id x).const_mul (9203 / 10000)).mul
    (((hasDerivAt_log hx0.ne').add ((hasDerivAt_log hx0.ne').log hlx.ne')).sub_const 1)
  convert h.sub h' using 1
  · ext y
    rfl
  · dsimp
    rw [log_mul (by norm_num) hx7.ne']
    field_simp
    ring


private lemma analytic_comparison (x : ℝ) (hx : 100 ≤ x) :
    (9203 / 10000) * x * (log x + log (log x) - 1) <
      (x - 7) * (log (35 / 8 * (x - 7)) - 1) + log 510510 := by
  let f : ℝ → ℝ := fun y => (y - 7) * (log (35 / 8 * (y - 7)) - 1) + log 510510 -
    (9203 / 10000) * y * (log y + log (log y) - 1)
  have hmono : MonotoneOn f (Set.Ici 100) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 100)
    · exact fun y hy => (comparison_deriv y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (comparison_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(comparison_deriv y (interior_subset hy)).deriv]
      exact (derivative_positive y (interior_subset hy)).le
  have h := hmono (by simp) hx hx
  have hb := comparison_base
  change f 100 ≤ f x at h
  dsimp [f] at h
  linarith


private lemma primorial_log_bound (k : ℕ) (hk : 99 ≤ k) :
    (k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) <
      log (primorial (Nat.nth Nat.Prime k) : ℝ) := by
  let n := k - 6
  have hn : 93 ≤ n := by dsimp [n]; omega
  have he : n + 6 = k := by dsimp [n]; omega
  have hcast : (n : ℝ) = (k + 1 : ℝ) - 7 := by exact_mod_cast (by omega : (n : ℤ) = k + 1 - 7)
  have hp := prime_product_bound n
  rw [he] at hp
  have hlog := log_le_log (by positivity : (0 : ℝ) < 510510 * (35 / 8) ^ n * n.factorial) hp
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow] at hlog
  have hs := Stirling.le_log_factorial_stirling (by omega : n ≠ 0)
  have hln : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlpi : 0 ≤ log (2 * Real.pi) := log_nonneg (by linarith [Real.pi_gt_three])
  have hx : (100 : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : 100 ≤ k + 1)
  have ha := analytic_comparison (k + 1) hx
  rw [← hcast, log_mul (by norm_num) (by exact_mod_cast (by omega : n ≠ 0))] at ha
  have hcoarse : (9203 / 10000) * (k + 1 : ℝ) *
      (log (k + 1) + log (log (k + 1)) - 1) <
        log (primorial (Nat.nth Nat.Prime k) : ℝ) := by nlinarith
  have hlx := lt_of_lt_of_le log100_bounds.1 (log_le_log (by norm_num) hx)
  have hll : 0 ≤ log (log (k + 1 : ℝ)) := log_nonneg (by linarith)
  have hS : 0 < (k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) := by
    apply mul_pos (by linarith)
    linarith
  have h := mul_lt_mul_of_pos_left log251_upper hS
  nlinarith

private lemma prime_log_bound (k j : ℕ) (hk : 99 ≤ k) (hjk : j ≤ k + 1) :
    2 * log (Nat.nth Nat.Prime (j - 1)) < log (primorial (Nat.nth Nat.Prime k) : ℝ) := by
  have hpred : (Prime : ℕ → Prop) = Nat.Prime :=
    funext fun p => propext (Nat.prime_iff (p := p)).symm
  have hb := bonse_inequality k (by omega)
  rw [hpred] at hb
  have hp : (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i) ≤ primorial (Nat.nth Nat.Prime k) := by
    rw [← prime_product_eq, Finset.prod_range_succ]
    have := (Nat.prime_nth_prime k).two_le
    nlinarith
  have hb' : (Nat.nth Nat.Prime k : ℝ) ^ 2 < (primorial (Nat.nth Nat.Prime k) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hb hp)
  have hk0 : (0 : ℝ) < Nat.nth Nat.Prime k := by
    exact_mod_cast (Nat.prime_nth_prime k).pos
  have hl := log_lt_log (pow_pos hk0 2) hb'
  rw [log_pow] at hl
  have hle : (Nat.nth Nat.Prime (j - 1) : ℝ) ≤ Nat.nth Nat.Prime k := by
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : j - 1 ≤ k)
  have hj0 : (0 : ℝ) < Nat.nth Nat.Prime (j - 1) := by
    exact_mod_cast (Nat.prime_nth_prime (j - 1)).pos
  have hjlog := log_le_log hj0 hle
  norm_num only [Nat.cast_ofNat] at hl
  linarith

private lemma lower_expression_pos (k : ℕ) (hk : 99 ≤ k) :
    2 < (k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) := by
  have hx : (100 : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : 100 ≤ k + 1)
  have hlx := lt_of_lt_of_le log100_bounds.1 (log_le_log (by norm_num) hx)
  have hll : 0 ≤ log (log (k + 1 : ℝ)) := log_nonneg (by linarith)
  have hc : (0.69 : ℝ) < log (251 / 100) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 251 / 100)
    linarith [log_two_gt_d9]
  have hS : (360 : ℝ) < (k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) := by
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hc
    (by linarith : 0 < (k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))
  nlinarith


/-- **Lower bound for the double logarithm of a primorial divided by one of its primes.** Let
$p_\ell$ be the $\ell$-th prime ($p_1 = 2$) and $\log$ the natural logarithm. For natural numbers
$k \ge 99$ and $j$ with $1 \le j \le k + 1$, let $m = p_1 p_2 \cdots p_{k+1} / p_j$. Then

$$\log \log m > \log\bigl((k+1)(\log(k+1) + \log \log(k+1) - 1) \log 2.51 - \log p_j\bigr).$$

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Lemma 4 (`integers-2026-A86-lem-4`).
-/
public theorem log_log_primorial_div_prime_gt (k j : ℕ) (hk : 99 ≤ k) (hj : 1 ≤ j)
    (hjk : j ≤ k + 1) :
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) -
        log (Nat.nth Nat.Prime (j - 1))) <
      log (log ((primorial (Nat.nth Nat.Prime k) : ℝ) / Nat.nth Nat.Prime (j - 1)))
    := by
  let A : ℝ := (k + 1) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100)
  let B : ℝ := log (primorial (Nat.nth Nat.Prime k) : ℝ)
  let t : ℝ := log (Nat.nth Nat.Prime (j - 1))
  have hA : 2 < A := lower_expression_pos k hk
  have hAB : A < B := primorial_log_bound k hk
  have hBt : 2 * t < B := by
    simpa only [Nat.sub_add_cancel hj] using
      prime_log_bound k (j - 1 + 1) hk (by omega)
  have hB : 1 < B - t := by linarith
  have habs : |A - t| < B - t := by
    rw [abs_lt]
    constructor <;> linarith
  have hP : (primorial (Nat.nth Nat.Prime k) : ℝ) ≠ 0 := by
    exact_mod_cast primorial_ne_zero (Nat.nth Nat.Prime k)
  have hp : (Nat.nth Nat.Prime (j - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_nth_prime (j - 1)).ne_zero
  rw [log_div hP hp]
  change log (A - t) < log (B - t)
  by_cases he : A - t = 0
  · rw [he, log_zero]
    exact log_pos hB
  · rw [← log_abs (A - t)]
    exact log_lt_log (abs_pos.mpr he) habs

end

end MetaMathlibExt
