/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.CentralBinomProductEquationLeTen
public import MathlibExt.NumberTheory.CentralBinomProductEquationOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSmall
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubTwo
public import MathlibExt.NumberTheory.CentralBinomProductInequality
public import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeCentralBinomMulChooseSubThree

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import MathlibExt.NumberTheory.PrimeInterval.Breusch
import MathlibExt.NumberTheory.RemainderSetBoundsPrimeCounting

/-!
# Central binomial products with the first index at least the second

`MetaMathlibExt.centralBinom_add_ne_of_half_le_of_two_le` rules out equality for a
positive second index and shifts at least two. For second indices of at least three,
the proof finds a prime divisor of the numerator of the ratio of central coefficients.

## References

* Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
  INTEGERS 26 (2026), Article A26, Lemma 8.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

section Helpers

private lemma centralBinom_mul_ascFactorial (a b : ℕ) :
    (a + b).centralBinom * (a + 1).ascFactorial b =
      a.centralBinom * 2 ^ b * ∏ i ∈ range b, (2 * a + 2 * i + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.ascFactorial_succ, prod_range_succ, pow_succ,
      show a + (b + 1) = a + b + 1 by omega, show a + 1 + b = a + b + 1 by omega]
    calc
      _ = ((a + b + 1) * (a + b + 1).centralBinom) * (a + 1).ascFactorial b := by ring
      _ = 2 * (2 * (a + b) + 1) * ((a + b).centralBinom * (a + 1).ascFactorial b) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ = _ := by rw [ih]; ring

private lemma centralBinom_lt_mul_four_pow (a b : ℕ) (hb : 0 < b) :
    (a + b).centralBinom < a.centralBinom * 4 ^ b := by
  have hstep (n : ℕ) : (n + 1).centralBinom < 4 * n.centralBinom := by
    apply Nat.lt_of_mul_lt_mul_left (a := n + 1)
    rw [Nat.succ_mul_centralBinom_succ]
    calc
      _ < (4 * (n + 1)) * n.centralBinom :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.centralBinom_pos n)
      _ = _ := by ring
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  clear hb
  induction b with
  | zero => simpa [mul_comm] using hstep a
  | succ b ih =>
    change (a + (b + 1 + 1)).centralBinom < a.centralBinom * 4 ^ (b + 1 + 1)
    rw [← Nat.add_assoc]
    refine (hstep _).trans ?_
    rw [pow_succ, ← mul_assoc, mul_comm _ 4]
    exact Nat.mul_lt_mul_of_pos_left ih (by decide)

private lemma four_pow_le_choose_three_mul (b : ℕ) (hb : 3 ≤ b) :
    4 ^ b ≤ (3 * b).choose b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction d with
  | zero => decide
  | succ d ih =>
    let n := 3 + d
    change 4 ^ n ≤ (3 * n).choose n at ih
    change 4 ^ (n + 1) ≤ (3 * (n + 1)).choose (n + 1)
    have hgrow (j : ℕ) :
        (3 * n + j).choose (n + 1) + (3 * n).choose n ≤
          (3 * n + j + 1).choose (n + 1) := by
      rw [Nat.choose_succ_succ']
      have h := Nat.choose_le_choose n (show 3 * n ≤ 3 * n + j by omega)
      omega
    have hnext : (3 * n).choose n ≤ (3 * n).choose (n + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [n]; omega)
    have h₀ := hgrow 0
    simp only [add_zero] at h₀
    have h₁ := hgrow 1
    rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega] at h₁
    have h₂ := hgrow 2
    rw [pow_succ, show 3 * (n + 1) = 3 * n + 2 + 1 by omega]
    omega

private lemma prime_le_choose_top {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (hd : p ∣ n.choose k) : p ≤ n := by
  have hfac : n.choose k ∣ n.factorial := by
    refine ⟨k.factorial * (n - k).factorial, ?_⟩
    simpa [mul_assoc] using (Nat.choose_mul_factorial_mul_factorial hk).symm
  exact (hp.dvd_factorial).mp (hd.trans hfac)

private lemma not_dvd_odd_block {a b p j : ℕ} (hp : p.Prime) (hpb : 2 * b < p)
    (hj : j < b) (hdiv : p ∣ a + 1 + j) :
    ¬ p ∣ ∏ i ∈ range b, (2 * a + 2 * i + 1) := by
  intro h
  obtain ⟨i, hi, hodd⟩ :=
    (hp.prime.dvd_finsetProd_iff (fun i : ℕ ↦ 2 * a + 2 * i + 1)).mp h
  have hi' := mem_range.mp hi
  have heven : p ∣ 2 * (a + 1 + j) := dvd_mul_of_dvd_right hdiv _
  by_cases hji : j < i
  · have hdiff := Nat.dvd_sub hodd heven
    have hpos : 0 < 2 * a + 2 * i + 1 - 2 * (a + 1 + j) := by omega
    have := Nat.le_of_dvd hpos hdiff
    omega
  · have hdiff := Nat.dvd_sub heven hodd
    have hpos : 0 < 2 * (a + 1 + j) - (2 * a + 2 * i + 1) := by omega
    have := Nat.le_of_dvd hpos hdiff
    omega

private lemma no_eq_of_prime_in_block {x a b p : ℕ} (hb : 3 ≤ b)
    (hp : p.Prime) (hpb : 3 * b < p) (hd : p ∣ (2 * a + 1).ascFactorial (2 * b)) :
    (a + b).centralBinom ≠ a.centralBinom * (x + 2 * b).choose b := by
  intro heq
  have hsmall : x + 2 * b < 3 * b := by
    by_contra! hlarge
    have h := (four_pow_le_choose_three_mul b hb).trans (Nat.choose_le_choose b hlarge)
    have hlt := centralBinom_lt_mul_four_pow a b (by omega)
    rw [heq] at hlt
    exact hlt.not_ge (Nat.mul_le_mul_left _ h)
  have hscale := centralBinom_mul_ascFactorial a b
  simp only [heq, mul_assoc] at hscale
  have hid := Nat.mul_left_cancel (Nat.centralBinom_pos a) hscale
  have hp2 : ¬ p ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hpPow : ¬ p ∣ 2 ^ b := fun h ↦ hp2 (hp.dvd_of_dvd_pow h)
  have hden : ¬ p ∣ (a + 1).ascFactorial b := by
    intro h
    obtain ⟨j, hj, hdiv⟩ := hp.dvd_ascFactorial_iff.mp h
    have hleft : p ∣ (x + 2 * b).choose b * (a + 1).ascFactorial b :=
      dvd_mul_of_dvd_right h _
    rw [hid] at hleft
    exact (hp.dvd_mul.mp hleft).elim hpPow (not_dvd_odd_block hp (by omega) hj hdiv)
  obtain ⟨i, hi, hdiv⟩ := hp.dvd_ascFactorial_iff.mp hd
  have hi_even : i % 2 = 0 := by
    by_contra! hi'
    have hre : 2 * a + 1 + i = 2 * (a + 1 + i / 2) := by omega
    rw [hre] at hdiv
    exact hden (hp.dvd_ascFactorial_iff.mpr
      ⟨i / 2, by omega, (hp.dvd_mul.mp hdiv).resolve_left hp2⟩)
  have hre : 2 * a + 1 + i = 2 * a + 2 * (i / 2) + 1 := by omega
  rw [hre] at hdiv
  have hpProd := hdiv.trans (dvd_prod_of_mem (fun j ↦ 2 * a + 2 * j + 1)
    (mem_range.mpr (by omega : i / 2 < b)))
  have hleft : p ∣ (x + 2 * b).choose b * (a + 1).ascFactorial b := by
    rw [hid]
    exact dvd_mul_of_dvd_right hpProd _
  have hle := prime_le_choose_top hp (by omega) ((hp.dvd_mul.mp hleft).resolve_right hden)
  omega

private lemma no_eq_of_two (a : ℕ) (ha : 15 ≤ a) :
    (a + 2).centralBinom ≠ a.centralBinom * 15 := by
  intro heq
  have h := centralBinom_mul_ascFactorial a 2
  simp only [heq, mul_assoc] at h
  have hc := Nat.mul_left_cancel (Nat.centralBinom_pos a) h
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, prod_range_succ, prod_range_zero,
    mul_one, one_mul, Nat.mul_zero, add_zero, Nat.reducePow] at hc
  nlinarith [Nat.mul_le_mul_left a ha]

private lemma factorial_two_mul_le (b : ℕ) :
    ((2 * b).factorial : ℝ) ≤ ((b : ℝ) + 1) ^ (2 * b) := by
  have hsplit :
      ((2 * b).factorial : ℝ) =
        ∏ i ∈ range b, ((i : ℝ) + 1) * ((2 * b : ℝ) - i) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, prod_mul_distrib]
    push_cast
    rw [show 2 * b = b + b by omega, prod_range_add]
    congr 1
    rw [← prod_range_reflect]
    apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    push_cast [Nat.cast_sub (show i ≤ b - 1 by omega),
      Nat.cast_sub (show 1 ≤ b by omega)]
    ring
  rw [hsplit, pow_mul, pow_eq_prod_const (((b : ℝ) + 1) ^ 2) b]
  apply prod_le_prod₀
  · intro i hi
    have hiR : (i : ℝ) ≤ b := by exact_mod_cast (mem_range.mp hi).le
    exact mul_nonneg (by positivity) (by linarith)
  · intro i _
    nlinarith [sq_nonneg ((i : ℝ) - b + 1 / 2), Nat.cast_nonneg (α := ℝ) b]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks the prime counts and power inequalities for 3 ≤ b < 72.
private lemma base_bound_finite :
    ∀ b < 72, 3 ≤ b →
      (3 * b).primeCounting ≤ 2 * b ∧
      (2 * b).factorial * (18 * b) ^ (3 * b).primeCounting < (16 * b + 1) ^ (2 * b) := by
  intro b hb h3
  interval_cases b <;> decide +kernel

private lemma base_bound (b : ℕ) (hb : 3 ≤ b) :
    (3 * b).primeCounting ≤ 2 * b ∧
      (2 * b).factorial * (18 * b) ^ (3 * b).primeCounting < (16 * b + 1) ^ (2 * b) := by
  by_cases h72 : b < 72
  · exact base_bound_finite b h72 hb
  have hbR : (72 : ℝ) ≤ b := by exact_mod_cast (show 72 ≤ b by omega)
  have hb0 : (0 : ℝ) < b := by linarith
  have hlog : 0 < Real.log (3 * (b : ℝ)) := Real.log_pos (by linarith)
  have hlog216 : Real.log (216 : ℝ) ≤ Real.log (3 * (b : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h6 : 3 * Real.log (6 : ℝ) ≤ Real.log (3 * (b : ℝ)) := by
    have he : Real.log (216 : ℝ) = 3 * Real.log (6 : ℝ) := by
      rw [show (216 : ℝ) = 6 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlog18 : Real.log (18 * (b : ℝ)) ≤ (4 / 3) * Real.log (3 * (b : ℝ)) := by
    rw [show 18 * (b : ℝ) = 6 * (3 * b) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hpi := primeCounting_le_thirteen_tenths (n := 3 * b) (by omega)
  push_cast at hpi
  have hloglower : (2 : ℝ) < Real.log (3 * (b : ℝ)) := by
    have hl : Real.log (16 : ℝ) ≤ Real.log (3 * (b : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at hl
    norm_num at hl
    linarith only [hl, Real.log_two_gt_d9]
  have hq : ((3 * b).primeCounting : ℝ) ≤ 2 * b := by
    apply hpi.trans
    apply (div_le_iff₀ hlog).2
    nlinarith [mul_nonneg hb0.le (sub_nonneg.mpr hloglower.le)]
  refine ⟨by exact_mod_cast hq, ?_⟩
  have hlog15 : (13 / 5 : ℝ) < Real.log 15 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
    rw [Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h
    linarith [Real.log_two_gt_d9]
  have hexp : (18 * (b : ℝ)) ^ (3 * b).primeCounting < 15 ^ (2 * b) := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    calc
      ((3 * b).primeCounting : ℝ) * Real.log (18 * (b : ℝ)) ≤
          ((3 * b).primeCounting : ℝ) * ((4 / 3) * Real.log (3 * (b : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog18 (by positivity)
      _ ≤ (26 / 5) * b := by
        have h := (le_div_iff₀ hlog).mp hpi
        linarith
      _ < (2 * (b : ℝ)) * Real.log 15 := by nlinarith
  exact_mod_cast (calc
    ((2 * b).factorial : ℝ) * (18 * (b : ℝ)) ^ (3 * b).primeCounting ≤
        ((b : ℝ) + 1) ^ (2 * b) * (18 * (b : ℝ)) ^ (3 * b).primeCounting :=
      mul_le_mul_of_nonneg_right (factorial_two_mul_le b) (by positivity)
    _ < ((b : ℝ) + 1) ^ (2 * b) * 15 ^ (2 * b) :=
      mul_lt_mul_of_pos_left hexp (by positivity)
    _ ≤ (16 * (b : ℝ) + 1) ^ (2 * b) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _)

private lemma bound_of_base {b n : ℕ} (hb : 3 ≤ b) (hn : 18 * b ≤ n) :
    (2 * b).factorial * n ^ (3 * b).primeCounting < (n + 1 - 2 * b) ^ (2 * b) := by
  obtain ⟨hq, hbase⟩ := base_bound b hb
  have hbR : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  let t : ℝ := (n : ℝ) / (18 * (b : ℝ))
  have ht : 1 ≤ t := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 18 * b)).2
    rw [one_mul]
    exact_mod_cast hn
  have htn : (18 * (b : ℝ)) * t = (n : ℝ) := by
    dsimp only [t]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
  have hbaseR : ((2 * b).factorial : ℝ) * (18 * (b : ℝ)) ^ (3 * b).primeCounting <
      (16 * (b : ℝ) + 1) ^ (2 * b) := by exact_mod_cast hbase
  have hm : (16 * (b : ℝ) + 1) * t ≤ (n : ℝ) + 1 - 2 * b := by
    nlinarith [mul_nonneg (show 0 ≤ (2 * (b : ℝ) - 1) by linarith)
      (sub_nonneg.mpr ht)]
  have hR : ((2 * b).factorial : ℝ) * (n : ℝ) ^ (3 * b).primeCounting <
      ((n : ℝ) + 1 - 2 * b) ^ (2 * b) := calc
    _ = ((2 * b).factorial : ℝ) * (18 * (b : ℝ)) ^ (3 * b).primeCounting *
        t ^ (3 * b).primeCounting := by rw [mul_assoc, ← mul_pow, htn]
    _ ≤ ((2 * b).factorial : ℝ) * (18 * (b : ℝ)) ^ (3 * b).primeCounting * t ^ (2 * b) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hq) (by positivity)
    _ < (16 * (b : ℝ) + 1) ^ (2 * b) * t ^ (2 * b) :=
      mul_lt_mul_of_pos_right hbaseR (pow_pos (zero_lt_one.trans_le ht) _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hm _
  exact_mod_cast (by
    rw [Nat.cast_sub (show 2 * b ≤ n + 1 by omega)]
    push_cast
    exact hR : ((2 * b).factorial : ℝ) * (n : ℝ) ^ (3 * b).primeCounting <
      ((n + 1 - 2 * b : ℕ) : ℝ) ^ (2 * b))

private lemma choose_le_pow_primeCounting {n k m : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ m) :
    n.choose k ≤ n ^ m.primeCounting := by
  have hsub : (n.choose k).primeFactors ⊆ m.primesLE := by
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨hsmall p hp' hd, hp'⟩
  calc
    n.choose k = ∏ p ∈ (n.choose k).primeFactors, p ^ (n.choose k).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.choose_pos hk).ne'
    _ ≤ ∏ _p ∈ (n.choose k).primeFactors, n :=
      prod_le_prod fun _ _ ↦ Nat.pow_factorization_choose_le hn
    _ = n ^ (n.choose k).primeFactors.card := prod_const _
    _ ≤ n ^ m.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Nat.pow_le_pow_right hn (card_le_card hsub)

private lemma exists_prime_in_large_block (a b : ℕ) (hb : 3 ≤ b) (ha : 8 * b ≤ a) :
    ∃ p, p.Prime ∧ 3 * b < p ∧ p ∣ (2 * a + 1).ascFactorial (2 * b) := by
  let n := 2 * (a + b)
  by_contra! h
  have hsmall (p : ℕ) (hp : p.Prime) (hd : p ∣ n.choose (2 * b)) : p ≤ 3 * b := by
    by_contra! hpbig
    apply h p hp hpbig
    have hf := Nat.ascFactorial_eq_factorial_mul_choose (2 * a) (2 * b)
    rw [show 2 * a + 2 * b = n by dsimp [n]; omega] at hf
    rw [hf]
    exact dvd_mul_of_dvd_right hd _
  have hu := choose_le_pow_primeCounting
    (by dsimp [n]; omega : 0 < n) (by dsimp [n]; omega : 2 * b ≤ n) hsmall
  have he := Nat.ascFactorial_eq_factorial_mul_choose (2 * a) (2 * b)
  have hp : (n + 1 - 2 * b) ^ (2 * b) ≤ (2 * a + 1).ascFactorial (2 * b) := by
    rw [show n + 1 - 2 * b = 2 * a + 1 by dsimp [n]; omega]
    exact Nat.pow_succ_le_ascFactorial _ _
  rw [he, show 2 * a + 2 * b = n by dsimp [n]; omega] at hp
  exact (bound_of_base hb (by dsimp [n]; omega)).not_ge
    (hp.trans (Nat.mul_le_mul_left _ hu))

private lemma exists_prime_in_short_block (a b : ℕ) (hab : b ≤ a) (ha : a ≤ 8 * b)
    (hk : 150 ≤ a + b) :
    ∃ p, p.Prime ∧ 3 * b < p ∧ p ∣ (2 * a + 1).ascFactorial (2 * b) := by
  let u : ℝ := max (3 * (b : ℝ)) (2 * (a : ℝ))
  have haR : (b : ℝ) ≤ a := by exact_mod_cast hab
  have habR : (a : ℝ) ≤ 8 * b := by exact_mod_cast ha
  have hkR : (150 : ℝ) ≤ a + b := by exact_mod_cast hk
  have hu : (48 : ℝ) ≤ u := le_trans (by linarith) (le_max_right _ _)
  obtain ⟨p, hp, hlow, hupp⟩ :=
    MathlibExt.NumberTheory.BreuschWanted.breusch_prime_interval u hu
  have hi : 2 * a < p := by
    exact_mod_cast ((le_max_right (3 * (b : ℝ)) (2 * (a : ℝ))).trans_lt hlow)
  have hj : p ≤ 2 * (a + b) := by
    have hlim : (9 / 8 : ℝ) * u ≤ 2 * (a + b) := by
      rw [mul_max_of_nonneg _ _ (by norm_num)]
      exact max_le (by linarith) (by linarith)
    exact_mod_cast (hupp.le.trans hlim)
  refine ⟨p, hp, ?_, hp.dvd_ascFactorial_iff.mpr ⟨p - (2 * a + 1), by omega, ?_⟩⟩
  · exact_mod_cast ((le_max_left (3 * (b : ℝ)) (2 * (a : ℝ))).trans_lt hlow)
  · rw [show 2 * a + 1 + (p - (2 * a + 1)) = p by omega]

end Helpers

/-- **Central binomial products with $x \ge 2$ and $a \ge b$.** Let $x$, $a$, $b$ be natural
numbers with $x \ge 2$ and $1 \le b \le a$. Then
$\binom{2(a+b)}{a+b} \ne \binom{2a}{a}\binom{x+2b}{b}$.

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Lemma 8 (`integers-2026-A26-lem-8`). -/
public theorem centralBinom_add_ne_of_half_le_of_two_le (x a b : ℕ) (hx : 2 ≤ x)
    (hb : 0 < b) (hab : a + b ≤ 2 * a) :
    (a + b).centralBinom ≠ a.centralBinom * (x + 2 * b).choose b := by
  intro heq
  have hb' : b ≤ a := by omega
  have ha : 0 < a := by omega
  have hxa : x < a := by
    by_contra! hax
    have h := (centralBinom_add_le_centralBinom_mul_choose_of_le x a b (by omega) hb hax).2
    exact (by omega : x ≠ 1) (h.mp heq).1
  by_cases hk : a + b < 150
  · exact centralBinom_add_ne_of_two_le_of_small x a b hx ha hb (by omega) hk heq
  by_cases hthree : 3 ≤ b
  · obtain ⟨p, hp, hpb, hd⟩ :=
      if h : 8 * b ≤ a then exists_prime_in_large_block a b hthree h
      else exists_prime_in_short_block a b hb' (by omega) (by omega)
    exact no_eq_of_prime_in_block hthree hp hpb hd heq
  have hchoose : 4 ^ b ≤ (x + 2 * b).choose b := by
    rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl
    · simpa using (show 4 ≤ x + 2 * 1 by omega)
    · by_cases hx' : x = 2
      · subst x
        exact ((no_eq_of_two a (by omega)) heq).elim
      · exact (by decide : 4 ^ 2 ≤ (7 : ℕ).choose 2).trans (Nat.choose_le_choose _ (by omega))
  apply (centralBinom_lt_mul_four_pow a b hb).not_ge
  rw [heq]
  exact Nat.mul_le_mul_left a.centralBinom hchoose

end

end MetaMathlibExt
