/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.ArithmeticFunction.TotientSqrtLowerBound
public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicPrimeMul
public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicPrimitiveDivisor
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesHomogenizedCyclotomicMemIcc
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesEqSubOneOfNotIsLargeZsigmondyPrime
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesHomogenizedCyclotomicPrimePowMul
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesPrimeDvdHomogenizedCyclotomicCases
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesPadicValIntHomogenizedCyclotomicOdd
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicProduct

/-!
# Avcı's classification of large Zsigmondy primes

Statements from Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62.

For coprime integers `a > b > 0` and `n > 1`, there is a large Zsigmondy prime for `(a, b, n)`
exactly when `(a, b, n)` is not one of the listed exceptions: `n = 2` with `a + b = 2 ^ s` or
`a + b = 3 · 2 ^ s`, or one of the finitely many triples with `n ∈ {4, 6, 10, 12, 18}`.

## Main results

* `MetaMathlibExt.exists_isLargeZsigmondyPrime_iff`: Avcı's classification (Theorem 1).

## Proof

Write `Φₙ(a, b)` for `MetaMathlibExt.homogenizedCyclotomic n a b`.

* In each exceptional case a large Zsigmondy prime would divide `Φₙ(a, b)`, whose value is
  computed explicitly; each of its prime divisors either divides an earlier term or equals
  `n + 1` with square not dividing `aⁿ - bⁿ`. For `n = 2`, a primitive prime divides `a + b`,
  so it is `3`, and `9` does not divide `a + b = 3 · 2 ^ s`.
* Conversely, suppose there is no large Zsigmondy prime. For `n = 2`, every odd prime divisor
  of `a + b` is primitive, hence equals `3`, and `9 ∤ a + b`. For `n ≥ 3`, the case analysis of
  prime divisors of `Φₙ(a, b)` shows that every prime factor `p` of `Φₙ(a, b)` divides
  `n (n + 1)` and `p² ∤ Φₙ(a, b)`, so `Φₙ(a, b) ∣ n (n + 1)`. Writing `Φₙ(a, b)²` as a product
  over the primitive complex `n`-th roots of unity and applying the weighted AM-GM inequality
  gives `(a² - ab + b²)^φ(n) ≤ Φₙ(a, b)²`. Together with `n³ ≤ 24 φ(n)⁴` this forces `n < 147`;
  a finite check leaves twenty values of `n`, and explicit values of `Φₙ(a, b)`, computed from
  the prime-multiple identities for homogenized cyclotomic values, finish the proof.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Polynomial

/-- For `‖ζ‖ = 1`, `‖x - ζ y‖² = (x - y)² + x y ‖1 - ζ‖²`. -/
private theorem norm_sub_mul_sq (x y : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖(x : ℂ) - ζ * (y : ℂ)‖ ^ 2 = (x - y) ^ 2 + x * y * ‖(1 : ℂ) - ζ‖ ^ 2 := by
  have hnorm : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    have h2 : ‖ζ‖ ^ 2 = 1 := by rw [hζ, one_pow]
    rwa [Complex.sq_norm, Complex.normSq_apply] at h2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  linear_combination (y ^ 2 - x * y) * hnorm

/-- The square of `Φₙ(a, b)` as a product over the primitive complex `n`-th roots of unity. -/
private theorem sq_homogenizedCyclotomic_eq_prod {n a b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    ((homogenizedCyclotomic n a b : ℤ) : ℝ) ^ 2 =
      ∏ ζ ∈ primitiveRoots n ℂ, (((a : ℝ) - b) ^ 2 + (a : ℝ) * b * ‖(1 : ℂ) - ζ‖ ^ 2) := by
  have hbC : (((b : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast hb.ne'
  have hbC' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hcast := homogenizedCyclotomic_cast (K := ℂ) n (a : ℤ) (b : ℤ) hbC
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn.ne'),
    eval_prod] at hcast
  simp only [eval_sub, eval_X, eval_C, Int.cast_natCast] at hcast
  have hprod : (b : ℂ) ^ n.totient * ∏ μ ∈ primitiveRoots n ℂ, ((a : ℂ) / b - μ) =
      ∏ μ ∈ primitiveRoots n ℂ, ((a : ℂ) - μ * b) := by
    rw [← Complex.card_primitiveRoots n, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [mul_sub, mul_div_cancel₀ _ hbC', mul_comm (b : ℂ) μ]
  rw [hprod] at hcast
  have hnorm : ‖(((homogenizedCyclotomic n a b : ℤ)) : ℂ)‖ ^ 2 =
      ∏ μ ∈ primitiveRoots n ℂ, ‖(a : ℂ) - μ * b‖ ^ 2 := by
    rw [hcast, norm_prod, ← Finset.prod_pow]
  have hLHS : ‖(((homogenizedCyclotomic n a b : ℤ)) : ℂ)‖ ^ 2 =
      ((homogenizedCyclotomic n a b : ℤ) : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_intCast]
    ring
  rw [← hLHS, hnorm]
  refine Finset.prod_congr rfl fun μ hμ => ?_
  have hμ1 : ‖μ‖ = 1 := ((mem_primitiveRoots hn).mp hμ).norm'_eq_one hn.ne'
  have ea : (a : ℂ) = (((a : ℝ)) : ℂ) := by norm_cast
  have eb : (b : ℂ) = (((b : ℝ)) : ℂ) := by norm_cast
  rw [ea, eb]
  exact norm_sub_mul_sq _ _ hμ1

/-- For `n ≥ 2` the product of `‖1 - ζ‖²` over the primitive `n`-th roots of unity is at
least `1`. -/
private theorem one_le_prod_norm_sq {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ∏ ζ ∈ primitiveRoots n ℂ, ‖(1 : ℂ) - ζ‖ ^ 2 := by
  have h := sq_homogenizedCyclotomic_eq_prod (a := 1) (b := 1) (by omega : 0 < n) one_pos
  simp only [Nat.cast_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    one_mul, zero_add] at h
  rw [← h]
  have h1 : 1 ≤ homogenizedCyclotomic n 1 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [homogenizedCyclotomic_two]
      norm_num
    · rw [homogenizedCyclotomic_one_right]
      have := cyclotomic_pos hn2 (1 : ℤ)
      omega
  have h1' : (1 : ℝ) ≤ ((homogenizedCyclotomic n 1 1 : ℤ) : ℝ) := by exact_mod_cast h1
  nlinarith

/-- **Lower bound.** For `n ≥ 2` and `0 < b < a`, `(a² - ab + b²)^φ(n) ≤ Φₙ(a, b)²`. -/
private theorem pow_totient_le_sq_homogenizedCyclotomic {n a b : ℕ} (hn : 2 ≤ n) (hb : 0 < b)
    (hba : b < a) :
    ((a : ℝ) ^ 2 - a * b + b ^ 2) ^ n.totient ≤ ((homogenizedCyclotomic n a b : ℤ) : ℝ) ^ 2 := by
  rw [sq_homogenizedCyclotomic_eq_prod (by omega) hb]
  have ha : (0 : ℝ) < a := by exact_mod_cast (hb.trans hba)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ((a : ℝ) - b) ^ 2 = D := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (a : ℝ) * b = m := ⟨_, rfl⟩
  have hS' : (a : ℝ) ^ 2 - a * b + b ^ 2 = D + m := by rw [← hD, ← hm]; ring
  rw [hS', hD, hm]
  have hm0 : 0 < m := by rw [← hm]; positivity
  have hD0 : 0 ≤ D := by rw [← hD]; positivity
  have hS : 0 < D + m := by linarith
  have hSne : D + m ≠ 0 := hS.ne'
  obtain ⟨w, hw⟩ : ∃ w : ℝ, m / (D + m) = w := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [← hw]; positivity
  have hw1 : 0 ≤ 1 - w := by
    rw [← hw, sub_nonneg, div_le_one hS]
    linarith
  have key : ∀ ζ ∈ primitiveRoots n ℂ,
      (D + m) * (‖(1 : ℂ) - ζ‖ ^ 2) ^ w ≤ D + m * ‖(1 : ℂ) - ζ‖ ^ 2 := by
    intro ζ _
    have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw0 zero_le_one
      (sq_nonneg ‖(1 : ℂ) - ζ‖) (by ring)
    rw [Real.one_rpow, one_mul] at h
    calc (D + m) * (‖(1 : ℂ) - ζ‖ ^ 2) ^ w
        ≤ (D + m) * ((1 - w) * 1 + w * ‖(1 : ℂ) - ζ‖ ^ 2) := by gcongr
      _ = D + m * ‖(1 : ℂ) - ζ‖ ^ 2 := by
        rw [← hw]
        field_simp
        ring
  have hprod1 : 1 ≤ (∏ ζ ∈ primitiveRoots n ℂ, ‖(1 : ℂ) - ζ‖ ^ 2) ^ w :=
    Real.one_le_rpow (one_le_prod_norm_sq hn) hw0
  calc (D + m) ^ n.totient
      ≤ (D + m) ^ n.totient * (∏ ζ ∈ primitiveRoots n ℂ, ‖(1 : ℂ) - ζ‖ ^ 2) ^ w := by
        have := pow_pos hS n.totient
        nlinarith
    _ = ∏ ζ ∈ primitiveRoots n ℂ, ((D + m) * (‖(1 : ℂ) - ζ‖ ^ 2) ^ w) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Complex.card_primitiveRoots,
          Real.finsetProd_rpow _ _ (fun ζ _ => sq_nonneg _)]
    _ ≤ _ := Finset.prod_le_prod₀ (fun ζ _ => by positivity) key

/-- Natural-number form of the lower bound. -/
private theorem pow_totient_le_sq_nat {a b n N : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (hba : b < a)
    (hN : (N : ℤ) = homogenizedCyclotomic n a b) :
    (a ^ 2 + b ^ 2 - a * b) ^ n.totient ≤ N ^ 2 := by
  have h := pow_totient_le_sq_homogenizedCyclotomic hn hb hba
  rw [← hN] at h
  have hab : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith
  have hcast : ((a ^ 2 + b ^ 2 - a * b : ℕ) : ℝ) = (a : ℝ) ^ 2 - a * b + b ^ 2 := by
    rw [Nat.cast_sub hab]
    push_cast
    ring
  rw [← hcast] at h
  exact_mod_cast h

/-- `n³ ≤ φ(n)⁴ · gcd(2, n)³ · gcd(3, n)` for every natural number `n`. -/
private theorem cube_le_totient_pow_mul (n : ℕ) :
    n ^ 3 ≤ n.totient ^ 4 * (Nat.gcd 2 n ^ 3 * Nat.gcd 3 n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ hp]
    have hx : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
    have hx34 : (p ^ j) ^ 3 ≤ (p ^ j) ^ 4 := Nat.pow_le_pow_right hx (by norm_num)
    rcases hp.eq_two_or_odd' with rfl | hodd
    · rw [Nat.gcd_eq_left (dvd_pow_self 2 (Nat.succ_ne_zero j)),
        Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 2))]
      calc (2 ^ (j + 1)) ^ 3 = 8 * (2 ^ j) ^ 3 := by ring
        _ ≤ 8 * (2 ^ j) ^ 4 := by gcongr
        _ = (2 ^ j * (2 - 1)) ^ 4 * (2 ^ 3 * 1) := by ring
    · by_cases h3 : p = 3
      · subst h3
        rw [Nat.gcd_eq_left (dvd_pow_self 3 (Nat.succ_ne_zero j)),
          Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 2 3))]
        calc (3 ^ (j + 1)) ^ 3 = 27 * (3 ^ j) ^ 3 := by ring
          _ ≤ 48 * (3 ^ j) ^ 4 := by gcongr; norm_num
          _ = (3 ^ j * (3 - 1)) ^ 4 * (1 ^ 3 * 3) := by ring
      · have hp5 : 5 ≤ p := by
          obtain ⟨r, hr⟩ := hodd
          have := hp.two_le
          rcases (by omega : p = 3 ∨ 5 ≤ p) with h | h
          · exact absurd h h3
          · exact h
        rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right _
            ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))),
          Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right _
            ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)))]
        have hp34 : p ^ 3 ≤ (p - 1) ^ 4 := by
          obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          have hq : 4 ≤ q := by omega
          have hq2 : 4 * q ≤ q * q := Nat.mul_le_mul_right q hq
          have hq3 : 4 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right (q * q) hq
          have h1 : 4 * q ^ 3 ≤ q ^ 4 := by nlinarith
          have h2 : (q + 1) ^ 3 ≤ 4 * q ^ 3 := by nlinarith
          omega
        calc (p ^ (j + 1)) ^ 3 = (p ^ j) ^ 3 * p ^ 3 := by ring
          _ ≤ (p ^ j) ^ 4 * (p - 1) ^ 4 := Nat.mul_le_mul hx34 hp34
          _ = (p ^ j * (p - 1)) ^ 4 * (1 ^ 3 * 1) := by ring
  | zero => simp
  | one => simp
  | coprime a b _ _ hab iha ihb =>
    rw [Nat.totient_mul hab, Nat.Coprime.gcd_mul 2 hab, Nat.Coprime.gcd_mul 3 hab]
    calc (a * b) ^ 3 = a ^ 3 * b ^ 3 := by ring
      _ ≤ (a.totient ^ 4 * (Nat.gcd 2 a ^ 3 * Nat.gcd 3 a)) *
          (b.totient ^ 4 * (Nat.gcd 2 b ^ 3 * Nat.gcd 3 b)) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

/-- `n³ ≤ 24 φ(n)⁴` for every natural number `n`. -/
private theorem cube_le_totient_pow (n : ℕ) : n ^ 3 ≤ 24 * n.totient ^ 4 := by
  have h2 : Nat.gcd 2 n ≤ 2 := Nat.gcd_le_left n two_pos
  have h3 : Nat.gcd 3 n ≤ 3 := Nat.gcd_le_left n (by norm_num)
  calc n ^ 3 ≤ _ := cube_le_totient_pow_mul n
    _ ≤ n.totient ^ 4 * (2 ^ 3 * 3) := by gcongr
    _ = 24 * n.totient ^ 4 := by ring

private theorem pow_lt_three_pow {t : ℕ} (ht : 20 ≤ t) :
    2 ^ 24 * 24 ^ 16 * t ^ 64 < 3 ^ (12 * t) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h1 : 20 ^ 64 * (t + 1) ^ 64 ≤ 21 ^ 64 * t ^ 64 := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) 64
    have h2 : (t + 1) ^ 64 ≤ 531441 * t ^ 64 := by
      have h4 : 20 ^ 64 * (t + 1) ^ 64 ≤ 20 ^ 64 * (531441 * t ^ 64) :=
        h1.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))
      exact Nat.le_of_mul_le_mul_left h4 (by positivity)
    calc 2 ^ 24 * 24 ^ 16 * (t + 1) ^ 64 ≤ 2 ^ 24 * 24 ^ 16 * (531441 * t ^ 64) := by gcongr
      _ = 531441 * (2 ^ 24 * 24 ^ 16 * t ^ 64) := by ring
      _ < 531441 * 3 ^ (12 * t) := by gcongr
      _ = 3 ^ (12 * (t + 1)) := by ring

/-- If `3^φ(n) ≤ (n (n + 1))²` then `n < 147`. -/
private theorem lt_of_three_pow_totient_le {n : ℕ} (h : 3 ^ n.totient ≤ (n * (n + 1)) ^ 2) :
    n < 147 := by
  have hcube := cube_le_totient_pow n
  have ht : n.totient ≤ 19 := by
    by_contra hcon
    have hlt := pow_lt_three_pow (by omega : 20 ≤ n.totient)
    have hn1 : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    have : 3 ^ (12 * n.totient) ≤ 2 ^ 24 * 24 ^ 16 * n.totient ^ 64 :=
      calc 3 ^ (12 * n.totient) = (3 ^ n.totient) ^ 12 := by rw [mul_comm, pow_mul]
        _ ≤ ((n * (n + 1)) ^ 2) ^ 12 := Nat.pow_le_pow_left h 12
        _ ≤ ((2 * n ^ 2) ^ 2) ^ 12 := by gcongr
        _ = 2 ^ 24 * (n ^ 3) ^ 16 := by ring
        _ ≤ 2 ^ 24 * (24 * n.totient ^ 4) ^ 16 := by gcongr
        _ = 2 ^ 24 * 24 ^ 16 * n.totient ^ 64 := by ring
    omega
  have h17 : n ^ 3 ≤ 24 * 19 ^ 4 := hcube.trans (by gcongr)
  by_contra hcon
  have : 147 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
  norm_num at h17 this
  omega

private theorem mem_of_three_pow_totient_le {n : ℕ} (hn : 3 ≤ n)
    (h : 3 ^ n.totient ≤ (n * (n + 1)) ^ 2) :
    n ∈ ({3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 22, 24, 28, 30, 36, 42} :
      Finset ℕ) := by
  have key : ∀ n < 147, 3 ≤ n → 3 ^ n.totient ≤ (n * (n + 1)) ^ 2 →
      n ∈ ({3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 22, 24, 28, 30, 36, 42} :
        Finset ℕ) := by
    decide +kernel
  exact key n (lt_of_three_pow_totient_le h) hn h

private theorem mem_of_seven_pow_totient_le {n : ℕ} (hn : 3 ≤ n)
    (h : 7 ^ n.totient ≤ (n * (n + 1)) ^ 2) :
    n ∈ ({3, 4, 6, 8, 10, 12} : Finset ℕ) := by
  have key : ∀ n < 147, 3 ≤ n → 7 ^ n.totient ≤ (n * (n + 1)) ^ 2 →
      n ∈ ({3, 4, 6, 8, 10, 12} : Finset ℕ) := by
    decide +kernel
  exact key n (lt_of_three_pow_totient_le ((Nat.pow_le_pow_left (by norm_num) _).trans h)) hn h

/-- If no large Zsigmondy prime exists and `n ≥ 3`, then `Φₙ(a, b)` is a natural number
dividing `n (n + 1)`. -/
private theorem exists_nat_dvd_of_not_large {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hcop : a.Coprime b) (hn : 3 ≤ n) (H : ∀ p, ¬ IsLargeZsigmondyPrime a b n p) :
    ∃ N : ℕ, (N : ℤ) = homogenizedCyclotomic n a b ∧ N ∣ n * (n + 1) := by
  have hn0 : 0 < n := by omega
  have hΦpos : 0 < homogenizedCyclotomic n a b := by
    have h := (homogenizedCyclotomic_mem_Icc hb hba hn0).1
    have h1 : (1 : ℤ) ≤ (a : ℤ) - b := by
      have : (b : ℤ) < a := by exact_mod_cast hba
      omega
    have : (1 : ℤ) ≤ ((a : ℤ) - b) ^ n.totient := one_le_pow₀ h1
    omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = homogenizedCyclotomic n a b :=
    ⟨_, Int.toNat_of_nonneg hΦpos.le⟩
  refine ⟨N, hN, ?_⟩
  have hΦdvd : homogenizedCyclotomic n a b ∣ (a : ℤ) ^ n - (b : ℤ) ^ n := by
    rw [← prod_divisors_homogenizedCyclotomic hn0]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn0.ne')
  have key : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ n * (n + 1) ∧ ¬ p * p ∣ N := by
    intro p hp hpN
    have hpΦ : (p : ℤ) ∣ homogenizedCyclotomic n a b := by
      rw [← hN]
      exact_mod_cast hpN
    have hpd : (p : ℤ) ∣ (a : ℤ) ^ n - (b : ℤ) ^ n := hpΦ.trans hΦdvd
    have hex : ∃ k, 0 < k ∧ (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k := ⟨n, hn0, hpd⟩
    classical
    have hk := Nat.find_spec hex
    have hkmin : ∀ m, 0 < m → m < Nat.find hex → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m :=
      fun m hm hlt hdvd => Nat.find_min hex hlt ⟨hm, hdvd⟩
    have hsq : ¬ ((p : ℤ) ^ 2 ∣ homogenizedCyclotomic n a b) → ¬ p * p ∣ N := by
      intro h hpp
      apply h
      rw [← hN, sq]
      exact_mod_cast hpp
    rcases prime_dvd_homogenizedCyclotomic_cases hb hba hcop (by omega) hp hpΦ hk.1 hk.2
        hkmin with ⟨rfl, β, hβ, hnβ⟩ | ⟨-, -, hprim⟩ | ⟨hpn, -, -, -, hval⟩
    · refine ⟨even_iff_two_dvd.mp (Nat.even_mul_succ_self n), hsq ?_⟩
      have hb2 : ¬ 2 ∣ b :=
        not_dvd_right_of_prime_dvd_pow_sub_pow Nat.prime_two hcop hpd (by omega)
      have ha2 : ¬ 2 ∣ a :=
        not_dvd_left_of_prime_dvd_pow_sub_pow Nat.prime_two hpd (by omega) hb2
      have hβ2 : 2 ≤ β := by
        by_contra h
        obtain rfl : β = 1 := by omega
        rw [pow_one] at hnβ
        omega
      have hv := (padicValInt_two_homogenizedCyclotomic hba (Nat.odd_iff.mpr (by omega))
        (Nat.odd_iff.mpr (by omega)) hn0).2.2.1 ⟨β, hβ2, hnβ⟩
      rw [padicValInt_dvd_iff, hv]
      omega
    · have heq := eq_sub_one_of_not_isLargeZsigmondyPrime hb hba hcop (by omega) hprim (H p)
      refine ⟨?_, hsq fun h => H p ⟨hprim, Or.inl (h.trans hΦdvd)⟩⟩
      have : p = n + 1 := by
        have := hp.two_le
        omega
      rw [this]
      exact dvd_mul_left _ _
    · refine ⟨(Nat.dvd_of_mem_primeFactors hpn).mul_right _, hsq ?_⟩
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValInt_dvd_iff, hval]
      omega
  have hNsq : Squarefree N := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp =>
    (key p hp ((dvd_mul_left p p).trans hpp)).2 hpp
  rw [← Nat.prod_primeFactors_of_squarefree hNsq]
  refine (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) ?_).trans
    (Nat.prod_primeFactors_dvd _)
  intro p hp
  have hp' := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp'.1, (key p hp'.1 hp'.2.1).1, by positivity⟩

private theorem hc_prime_eq {q : ℕ} (hq : q.Prime) (x y : ℤ) :
    homogenizedCyclotomic q x y * (x - y) = x ^ q - y ^ q := by
  have h := (homogenizedCyclotomic_prime_mul hq one_pos x y).2 hq.not_dvd_one
  rwa [mul_one, homogenizedCyclotomic_one, homogenizedCyclotomic_one] at h

private theorem hc_eq_of_prime {q : ℕ} (hq : q.Prime) {x y v : ℤ} (hxy : x - y ≠ 0)
    (h : v * (x - y) = x ^ q - y ^ q) : homogenizedCyclotomic q x y = v :=
  mul_right_cancel₀ hxy ((hc_prime_eq hq x y).trans h.symm)

private theorem hc_eq_of_prime_mul {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m)
    {x y u v : ℤ} (hu : homogenizedCyclotomic m x y = u) (hu0 : u ≠ 0)
    (h : v * u = homogenizedCyclotomic m (x ^ p) (y ^ p)) :
    homogenizedCyclotomic (p * m) x y = v := by
  rw [← hu] at h hu0
  exact mul_right_cancel₀ hu0 (((homogenizedCyclotomic_prime_mul hp hm x y).2 hpm).trans h.symm)

private theorem hc_eq_of_prime_dvd {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m)
    (x y : ℤ) :
    homogenizedCyclotomic (p * m) x y = homogenizedCyclotomic m (x ^ p) (y ^ p) :=
  (homogenizedCyclotomic_prime_mul hp hm x y).1 hpm

private theorem hc_four (x y : ℤ) : homogenizedCyclotomic 4 x y = x ^ 2 + y ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, hc_eq_of_prime_dvd Nat.prime_two two_pos dvd_rfl,
    homogenizedCyclotomic_two]

private theorem hc_three {x y : ℤ} (hxy : x ≠ y) :
    homogenizedCyclotomic 3 x y = x ^ 2 + x * y + y ^ 2 :=
  hc_eq_of_prime Nat.prime_three (sub_ne_zero.mpr hxy) (by ring)

private theorem hc_six {x y : ℤ} (hy : 0 < y) (hxy : y < x) :
    homogenizedCyclotomic 6 x y = x ^ 2 - x * y + y ^ 2 := by
  have hx2 : y ^ 2 < x ^ 2 := by nlinarith
  exact hc_eq_of_prime_mul (p := 2) (m := 3) Nat.prime_two (by norm_num) (by norm_num)
    (hc_three hxy.ne') (ne_of_gt (by nlinarith)) (by rw [hc_three hx2.ne']; ring)

private theorem hc_twelve {x y : ℤ} (hy : 0 < y) (hxy : y < x) :
    homogenizedCyclotomic 12 x y = x ^ 4 - x ^ 2 * y ^ 2 + y ^ 4 := by
  rw [show (12 : ℕ) = 2 * 6 from rfl, hc_eq_of_prime_dvd Nat.prime_two (by norm_num)
    (by norm_num), hc_six (by positivity) (by nlinarith)]
  ring

private theorem hc_eighteen {x y : ℤ} (hy : 0 < y) (hxy : y < x) :
    homogenizedCyclotomic 18 x y = x ^ 6 - x ^ 3 * y ^ 3 + y ^ 6 := by
  have h3 : y ^ 3 < x ^ 3 := by
    have := pow_lt_pow_left₀ hxy hy.le (by norm_num : (3 : ℕ) ≠ 0)
    exact this
  rw [show (18 : ℕ) = 3 * 6 from rfl, hc_eq_of_prime_dvd Nat.prime_three (by norm_num)
    (by norm_num), hc_six (by positivity) h3]
  ring

private theorem hc_ten_aux {x y u w : ℤ} (hxy : x - y ≠ 0) (hu : u * (x - y) = x ^ 5 - y ^ 5)
    (hu0 : u ≠ 0) (hx2 : x ^ 2 - y ^ 2 ≠ 0)
    (hw : w * (x ^ 2 - y ^ 2) = (x ^ 2) ^ 5 - (y ^ 2) ^ 5) {v : ℤ} (h : v * u = w) :
    homogenizedCyclotomic 10 x y = v :=
  hc_eq_of_prime_mul (p := 2) (m := 5) Nat.prime_two (by norm_num) (by norm_num)
    (hc_eq_of_prime (by norm_num) hxy hu) hu0
    (by rw [hc_eq_of_prime (by norm_num) hx2 hw, h])

private theorem hc_ten_two_one : homogenizedCyclotomic 10 2 1 = 11 :=
  hc_ten_aux (u := 31) (w := 341) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem hc_ten_three_one : homogenizedCyclotomic 10 3 1 = 61 :=
  hc_ten_aux (u := 121) (w := 7381) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem hc_ten_three_two : homogenizedCyclotomic 10 3 2 = 55 :=
  hc_ten_aux (u := 211) (w := 11605) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


private theorem hc_eight (x y : ℤ) : homogenizedCyclotomic 8 x y = x ^ 4 + y ^ 4 := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, hc_eq_of_prime_dvd Nat.prime_two (by norm_num)
    (by norm_num), hc_four]
  ring

private theorem hc_three_two_one : homogenizedCyclotomic 3 2 1 = 7 := by
  rw [hc_three (by norm_num)]
  norm_num

private theorem hc_five_two_one : homogenizedCyclotomic 5 2 1 = 31 :=
  hc_eq_of_prime (by norm_num) (by norm_num) (by norm_num)

private theorem hc_seven_two_one : homogenizedCyclotomic 7 2 1 = 127 :=
  hc_eq_of_prime (by norm_num) (by norm_num) (by norm_num)

private theorem hc_eight_two_one : homogenizedCyclotomic 8 2 1 = 17 := by
  rw [hc_eight]
  norm_num

private theorem hc_nine_two_one : homogenizedCyclotomic 9 2 1 = 73 := by
  rw [show (9 : ℕ) = 3 * 3 from rfl, hc_eq_of_prime_dvd Nat.prime_three (by norm_num) dvd_rfl,
    hc_three (by norm_num)]
  norm_num

private theorem hc_sixteen_two_one : homogenizedCyclotomic 16 2 1 = 257 := by
  rw [show (16 : ℕ) = 2 * 8 from rfl, hc_eq_of_prime_dvd Nat.prime_two (by norm_num)
    (by norm_num), show (8 : ℕ) = 2 * 4 from rfl, hc_eq_of_prime_dvd Nat.prime_two
    (by norm_num) (by norm_num), hc_four]
  norm_num

private theorem hc_twentytwo_two_one : homogenizedCyclotomic 22 2 1 = 683 :=
  hc_eq_of_prime_mul (p := 2) (m := 11) Nat.prime_two (by norm_num) (by norm_num)
    (u := 2047) (hc_eq_of_prime (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by rw [hc_eq_of_prime (v := 1398101) (by norm_num) (by norm_num) (by norm_num)]; norm_num)

private theorem hc_seven_four_one : homogenizedCyclotomic 7 4 1 = 5461 :=
  hc_eq_of_prime (by norm_num) (by norm_num) (by norm_num)


private theorem hc_fourteen_two_one : homogenizedCyclotomic 14 2 1 = 43 :=
  hc_eq_of_prime_mul (p := 2) (m := 7) Nat.prime_two (by norm_num) (by norm_num)
    (u := 127) hc_seven_two_one (by norm_num) (by norm_num [hc_seven_four_one])

private theorem hc_twentyeight_two_one : homogenizedCyclotomic 28 2 1 = 3277 := by
  rw [show (28 : ℕ) = 2 * 14 from rfl, hc_eq_of_prime_dvd Nat.prime_two (by norm_num)
    (by norm_num)]
  exact hc_eq_of_prime_mul (p := 2) (m := 7) Nat.prime_two (by norm_num) (by norm_num)
    (u := 5461) (by norm_num [hc_seven_four_one]) (by norm_num)
    (by rw [hc_eq_of_prime (v := 17895697) (by norm_num) (by norm_num) (by norm_num)]; norm_num)

private theorem hc_fifteen_aux {x y u w v : ℤ} (hxy : x - y ≠ 0)
    (hu : u * (x - y) = x ^ 5 - y ^ 5) (hu0 : u ≠ 0) (hx3 : x ^ 3 - y ^ 3 ≠ 0)
    (hw : w * (x ^ 3 - y ^ 3) = (x ^ 3) ^ 5 - (y ^ 3) ^ 5) (h : v * u = w) :
    homogenizedCyclotomic 15 x y = v :=
  hc_eq_of_prime_mul (p := 3) (m := 5) Nat.prime_three (by norm_num) (by norm_num)
    (hc_eq_of_prime (by norm_num) hxy hu) hu0
    (by rw [hc_eq_of_prime (by norm_num) hx3 hw, h])

private theorem hc_fifteen_two_one : homogenizedCyclotomic 15 2 1 = 151 :=
  hc_fifteen_aux (u := 31) (w := 4681) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private theorem hc_twenty_two_one : homogenizedCyclotomic 20 2 1 = 205 := by
  rw [show (20 : ℕ) = 2 * 10 from rfl, hc_eq_of_prime_dvd Nat.prime_two (by norm_num)
    (by norm_num)]
  exact hc_ten_aux (u := 341) (w := 69905) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private theorem hc_twentyfour_two_one : homogenizedCyclotomic 24 2 1 = 241 := by
  rw [show (24 : ℕ) = 2 * 12 from rfl, hc_eq_of_prime_dvd Nat.prime_two (by norm_num)
    (by norm_num), hc_twelve (by norm_num) (by norm_num)]
  norm_num

private theorem hc_thirty_two_one : homogenizedCyclotomic 30 2 1 = 331 :=
  hc_eq_of_prime_mul (p := 2) (m := 15) Nat.prime_two (by norm_num) (by norm_num)
    (u := 151) hc_fifteen_two_one (by norm_num)
    (by
      rw [hc_fifteen_aux (u := 341) (w := 17043521) (v := 49981) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num)

private theorem hc_thirtysix_two_one : homogenizedCyclotomic 36 2 1 = 4033 := by
  rw [show (36 : ℕ) = 2 * 18 from rfl, hc_eq_of_prime_dvd Nat.prime_two (by norm_num)
    (by norm_num), hc_eighteen (by norm_num) (by norm_num)]
  norm_num

private theorem hc_twentyone_aux {x y u w v : ℤ} (hxy : x - y ≠ 0)
    (hu : u * (x - y) = x ^ 7 - y ^ 7) (hu0 : u ≠ 0) (hx3 : x ^ 3 - y ^ 3 ≠ 0)
    (hw : w * (x ^ 3 - y ^ 3) = (x ^ 3) ^ 7 - (y ^ 3) ^ 7) (h : v * u = w) :
    homogenizedCyclotomic 21 x y = v :=
  hc_eq_of_prime_mul (p := 3) (m := 7) Nat.prime_three (by norm_num) (by norm_num)
    (hc_eq_of_prime (by norm_num) hxy hu) hu0
    (by rw [hc_eq_of_prime (by norm_num) hx3 hw, h])

private theorem hc_fortytwo_two_one : homogenizedCyclotomic 42 2 1 = 5419 :=
  hc_eq_of_prime_mul (p := 2) (m := 21) Nat.prime_two (by norm_num) (by norm_num)
    (u := 2359) (hc_twentyone_aux (u := 127) (w := 299593) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by
      rw [hc_twentyone_aux (u := 5461) (w := 69810262081) (v := 12783421) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num)

/-- A natural number `m ≠ 0` whose only prime factor is `3` and which `9` does not divide is
`1` or `3`. -/
private theorem eq_one_or_eq_three {m : ℕ} (hm0 : m ≠ 0) (h3 : ∀ p, p.Prime → p ∣ m → p = 3)
    (h9 : ¬ 9 ∣ m) : m = 1 ∨ m = 3 := by
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  right
  have hmin := h3 _ (Nat.minFac_prime hm1) (Nat.minFac_dvd m)
  obtain ⟨k, rfl⟩ : 3 ∣ m := hmin ▸ Nat.minFac_dvd m
  by_cases hk1 : k = 1
  · rw [hk1]
  exfalso
  have hk := h3 _ (Nat.minFac_prime hk1) ((Nat.minFac_dvd k).trans (dvd_mul_left k 3))
  obtain ⟨j, rfl⟩ : 3 ∣ k := hk ▸ Nat.minFac_dvd k
  exact h9 ⟨j, by ring⟩

/-- Case `n = 2`: without a large Zsigmondy prime, `a + b` is `2 ^ s` or `3 · 2 ^ s`. -/
private theorem exists_pow_of_not_large_two {a b : ℕ} (hb : 0 < b) (hcop : a.Coprime b)
    (H : ∀ p, ¬ IsLargeZsigmondyPrime a b 2 p) :
    ∃ s : ℕ, a + b = 2 ^ s ∨ a + b = 3 * 2 ^ s := by
  obtain ⟨s, m, hm, hab⟩ := Nat.exists_eq_two_pow_mul_odd (show a + b ≠ 0 by omega)
  have hodd : ∀ p, p.Prime → p ∣ m → p ≠ 2 := by
    rintro p - hpm rfl
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)
  have hprim : ∀ p, p.Prime → p ∣ m →
      IntegerSequence.IsPrimitivePrimeDivisor (fun k => (a : ℤ) ^ k - (b : ℤ) ^ k) 2 p := by
    intro p hp hpm
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpabZ : (p : ℤ) ∣ (a : ℤ) + b := by
      have : p ∣ a + b := hab ▸ dvd_mul_of_dvd_right hpm _
      exact_mod_cast this
    refine ⟨hp, one_le_two, hp.two_le, ?_, ?_⟩
    · change (p : ℤ) ∣ (a : ℤ) ^ 2 - (b : ℤ) ^ 2
      rw [show (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = ((a : ℤ) - b) * (a + b) by ring]
      exact dvd_mul_of_dvd_right hpabZ _
    · intro k hk1 hk2 hd
      obtain rfl : k = 1 := by omega
      simp only [pow_one] at hd
      have h2a : (p : ℤ) ∣ 2 * a := by
        have := dvd_add hpabZ hd
        rwa [show (a : ℤ) + b + (a - b) = 2 * a by ring] at this
      have h2b : (p : ℤ) ∣ 2 * b := by
        have := dvd_sub hpabZ hd
        rwa [show (a : ℤ) + b - (a - b) = 2 * b by ring] at this
      have hn2 : ¬ (p : ℤ) ∣ 2 := by
        intro h
        have : p ∣ 2 := by exact_mod_cast h
        exact hodd p hp hpm ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      have hpa : p ∣ a := by exact_mod_cast (hpZ.dvd_or_dvd h2a).resolve_left hn2
      have hpb : p ∣ b := by exact_mod_cast (hpZ.dvd_or_dvd h2b).resolve_left hn2
      have := Nat.dvd_gcd hpa hpb
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      exact hp.ne_one (Nat.dvd_one.mp this)
  have h3 : ∀ p, p.Prime → p ∣ m → p = 3 := by
    intro p hp hpm
    by_contra hp3
    apply H p ⟨hprim p hp hpm, Or.inr ?_⟩
    have := hp.two_le
    have := hodd p hp hpm
    omega
  have h9 : ¬ 9 ∣ m := by
    intro h9
    apply H 3 ⟨hprim 3 Nat.prime_three ((show 3 ∣ 9 by norm_num).trans h9), Or.inl ?_⟩
    have hZ : (9 : ℤ) ∣ (a : ℤ) + b := by
      have : 9 ∣ a + b := hab ▸ dvd_mul_of_dvd_right h9 _
      exact_mod_cast this
    change ((3 : ℕ) : ℤ) ^ 2 ∣ (a : ℤ) ^ 2 - (b : ℤ) ^ 2
    rw [show (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = ((a : ℤ) - b) * (a + b) by ring]
    exact dvd_mul_of_dvd_right (by norm_num; exact hZ) _
  rcases eq_one_or_eq_three (by rintro rfl; simp at hm) h3 h9 with rfl | rfl
  · exact ⟨s, Or.inl (by rw [hab, mul_one])⟩
  · exact ⟨s, Or.inr (by rw [hab, mul_comm])⟩

/-- Case `n = 2`: if `a + b` is `2 ^ s` or `3 · 2 ^ s`, there is no large Zsigmondy prime. -/
private theorem not_large_two {a b : ℕ} (hcop : a.Coprime b) {s : ℕ}
    (hs : a + b = 2 ^ s ∨ a + b = 3 * 2 ^ s) (p : ℕ) : ¬ IsLargeZsigmondyPrime a b 2 p := by
  rintro ⟨hprim, hlarge⟩
  have hp := hprim.prime
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ ((a : ℤ) - b) * ((a : ℤ) + b) := by
    rw [show ((a : ℤ) - b) * (a + b) = (a : ℤ) ^ 2 - (b : ℤ) ^ 2 by ring]
    exact hprim.dvd
  have hnd1 : ¬ (p : ℤ) ∣ (a : ℤ) - b := by
    have := hprim.not_dvd_of_lt (s := 1) le_rfl one_lt_two
    simpa using this
  have hpab : (p : ℤ) ∣ (a : ℤ) + b := (hpZ.dvd_or_dvd hdvd).resolve_left hnd1
  have hpab' : p ∣ a + b := by exact_mod_cast hpab
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hb2 : ¬ 2 ∣ b :=
      not_dvd_right_of_prime_dvd_pow_sub_pow Nat.prime_two hcop hprim.dvd (by norm_num)
    have ha2 : ¬ 2 ∣ a :=
      not_dvd_left_of_prime_dvd_pow_sub_pow Nat.prime_two hprim.dvd (by norm_num) hb2
    apply hnd1
    have : (2 : ℤ) ∣ (a : ℤ) - b := by omega
    exact_mod_cast this
  have hp3 : p = 3 := by
    rcases hs with hs | hs <;> rw [hs] at hpab'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow hpab')) hp2
    · rcases (Nat.Prime.dvd_mul hp).mp hpab' with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow h)) hp2
  subst hp3
  rcases hlarge with h9 | h3
  · have h9' : ((3 : ℕ) : ℤ) ^ 2 ∣ ((a : ℤ) - b) * ((a : ℤ) + b) := by
      rwa [show ((a : ℤ) - b) * (a + b) = (a : ℤ) ^ 2 - (b : ℤ) ^ 2 by ring]
    have h9Z := hpZ.pow_dvd_of_dvd_mul_left 2 hnd1 h9'
    have h9n : 9 ∣ a + b := by exact_mod_cast h9Z
    have h32 : ¬ 3 ∣ 2 ^ s := fun h => absurd (Nat.prime_three.dvd_of_dvd_pow h) (by norm_num)
    rcases hs with hs | hs <;> rw [hs] at h9n
    · exact h32 ((show 3 ∣ 9 by norm_num).trans h9n)
    · exact h32 (Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 3)
        (by rw [show 3 * 3 = 9 from rfl]; exact h9n))
  · omega

/-- A large Zsigmondy prime divides `Φₙ(a, b)`; hence it is ruled out by checking the
divisors of a known value of `Φₙ(a, b)`. -/
private theorem not_large_of_hc_eq {a b n V : ℕ} (hb : 0 < b) (hba : b < a)
    (hcop : a.Coprime b) (hn : 2 ≤ n) (hV : homogenizedCyclotomic n a b = V) (hV0 : V ≠ 0)
    (hcheck : ∀ p ∈ V.divisors, p.Prime → ¬ IsLargeZsigmondyPrime a b n p) :
    ∀ p, ¬ IsLargeZsigmondyPrime a b n p := by
  intro p hp
  have hdvd := dvd_homogenizedCyclotomic_of_isPrimitivePrimeDivisor (by omega) hb hba.ne' hcop
    hn hp.1
  rw [hV] at hdvd
  exact hcheck p (Nat.mem_divisors.mpr ⟨by exact_mod_cast hdvd, hV0⟩) hp.1.prime hp

private theorem false_of_hc_eq {n N V : ℕ} {x y : ℤ}
    (hN : (N : ℤ) = homogenizedCyclotomic n x y) (hV : homogenizedCyclotomic n x y = V)
    (hdvd : N ∣ n * (n + 1)) (hnd : ¬ V ∣ n * (n + 1)) : False := by
  have : N = V := by exact_mod_cast hN.trans hV
  exact hnd (this ▸ hdvd)

/-- Case `n ≥ 3`: without a large Zsigmondy prime, `(a, b, n)` is one of the finitely many
exceptions. -/
private theorem exc_of_not_large_of_three_le {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hcop : a.Coprime b) (hn : 3 ≤ n) (H : ∀ p, ¬ IsLargeZsigmondyPrime a b n p) :
    (n = 4 ∧ (a, b) ∈ ({(2, 1), (3, 1)} : Finset (ℕ × ℕ))) ∨
        (n = 6 ∧ (a, b) ∈ ({(2, 1), (3, 1), (3, 2), (5, 1), (5, 4)} : Finset (ℕ × ℕ))) ∨
        (n = 10 ∧ (a, b) ∈ ({(2, 1), (3, 2)} : Finset (ℕ × ℕ))) ∨
        (n = 12 ∧ (a, b) = (2, 1)) ∨ (n = 18 ∧ (a, b) = (2, 1)) := by
  obtain ⟨N, hN, hdvd⟩ := exists_nat_dvd_of_not_large hb hba hcop hn H
  have hNle : N ≤ n * (n + 1) := Nat.le_of_dvd (by positivity) hdvd
  have hT := pow_totient_le_sq_nat (by omega) hb hba hN
  obtain ⟨T, hTdef⟩ : ∃ T, a ^ 2 + b ^ 2 - a * b = T := ⟨_, rfl⟩
  rw [hTdef] at hT
  have hTZ : (T : ℤ) + a * b = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    have : T + a * b = a ^ 2 + b ^ 2 := by
      rw [← hTdef]
      exact Nat.sub_add_cancel (by nlinarith)
    exact_mod_cast this
  have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
  have hbaZ : (b : ℤ) < a := by exact_mod_cast hba
  have h4T : 3 * (a : ℤ) ^ 2 ≤ 4 * T := by nlinarith [sq_nonneg ((a : ℤ) - 2 * b)]
  have hT3 : 3 ≤ T := by
    have : (3 : ℤ) ≤ T := by nlinarith
    exact_mod_cast this
  have hsq : T ^ n.totient ≤ (n * (n + 1)) ^ 2 := hT.trans (Nat.pow_le_pow_left hNle 2)
  have hL := mem_of_three_pow_totient_le hn ((Nat.pow_le_pow_left hT3 _).trans hsq)
  by_cases h21 : a = 2 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h21
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp; done)
    · exact (false_of_hc_eq (V := 7) hN (by exact_mod_cast hc_three_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 31) hN (by exact_mod_cast hc_five_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 127) hN (by exact_mod_cast hc_seven_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 17) hN (by exact_mod_cast hc_eight_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 73) hN (by exact_mod_cast hc_nine_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 43) hN (by exact_mod_cast hc_fourteen_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 151) hN (by exact_mod_cast hc_fifteen_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 257) hN (by exact_mod_cast hc_sixteen_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 205) hN (by exact_mod_cast hc_twenty_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 683) hN (by exact_mod_cast hc_twentytwo_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 241) hN (by exact_mod_cast hc_twentyfour_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 3277) hN (by exact_mod_cast hc_twentyeight_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 331) hN (by exact_mod_cast hc_thirty_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 4033) hN (by exact_mod_cast hc_thirtysix_two_one) hdvd
        (by norm_num)).elim
    · exact (false_of_hc_eq (V := 5419) hN (by exact_mod_cast hc_fortytwo_two_one) hdvd
        (by norm_num)).elim
  · have ha3 : 3 ≤ a := by omega
    have hT7 : 7 ≤ T := by
      have ha3' : (3 : ℤ) ≤ a := by exact_mod_cast ha3
      have : (7 : ℤ) ≤ T := by nlinarith
      exact_mod_cast this
    have hL7 := mem_of_seven_pow_totient_le hn ((Nat.pow_le_pow_left hT7 _).trans hsq)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL7
    rcases hL7 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hN3 : (N : ℤ) = (a : ℤ) ^ 2 + a * b + (b : ℤ) ^ 2 := by rw [hN, hc_three hbaZ.ne']
      have : (N : ℤ) ≤ 12 := by exact_mod_cast hNle
      nlinarith
    · have hN4 : (N : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by rw [hN, hc_four]
      have ha4 : a ≤ 4 := by
        have : (N : ℤ) ≤ 20 := by exact_mod_cast hNle
        nlinarith
      interval_cases a <;> interval_cases b <;>
        first
          | exact absurd hcop (by decide)
          | (simp; done)
          | (norm_num at hN4; norm_cast at hN4; subst hN4; norm_num at hdvd)
    · have hN6 : (N : ℤ) = (a : ℤ) ^ 2 - a * b + (b : ℤ) ^ 2 := by rw [hN, hc_six hbZ hbaZ]
      have ha7 : a ≤ 7 := by
        have : (N : ℤ) ≤ 42 := by exact_mod_cast hNle
        nlinarith
      interval_cases a <;> interval_cases b <;>
        first
          | exact absurd hcop (by decide)
          | (simp; done)
          | (norm_num at hN6; norm_cast at hN6; subst hN6; norm_num at hdvd)
    · have hN8 : (N : ℤ) = (a : ℤ) ^ 4 + (b : ℤ) ^ 4 := by rw [hN, hc_eight]
      have : (N : ℤ) ≤ 72 := by exact_mod_cast hNle
      have ha3 : (3 : ℤ) ≤ a := by exact_mod_cast ha3
      nlinarith [pow_le_pow_left₀ (by norm_num) ha3 4, pow_pos hbZ 4]
    · have hφ : Nat.totient 10 = 4 := by decide
      rw [hφ] at hsq
      have hT10 : T ≤ 10 := by
        by_contra h
        have : 11 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left (by omega) 4
        norm_num at hsq this
        omega
      have ha3' : a ≤ 3 := by nlinarith
      interval_cases a
      interval_cases b
      · exact (false_of_hc_eq (V := 61) hN (by exact_mod_cast hc_ten_three_one) hdvd
          (by norm_num)).elim
      · simp
    · have hφ : Nat.totient 12 = 4 := by decide
      rw [hφ] at hsq
      have hT12 : T ≤ 12 := by
        by_contra h
        have : 13 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left (by omega) 4
        norm_num at hsq this
        omega
      have ha4 : a ≤ 4 := by nlinarith
      interval_cases a <;> interval_cases b <;>
        try first
          | exact absurd hcop (by decide)
          | (norm_num at hTdef; omega)
      · exact (false_of_hc_eq (V := 73) hN
          (by push_cast; rw [hc_twelve (by norm_num) (by norm_num)]; norm_num) hdvd
          (by norm_num)).elim
      · exact (false_of_hc_eq (V := 61) hN
          (by push_cast; rw [hc_twelve (by norm_num) (by norm_num)]; norm_num) hdvd
          (by norm_num)).elim

/-- In each exceptional case there is no large Zsigmondy prime. -/
private theorem not_large_of_exc {a b n : ℕ} (hb : 0 < b) (hba : b < a) (hcop : a.Coprime b)
    (hexc : (n = 2 ∧ ∃ s : ℕ, a + b = 2 ^ s ∨ a + b = 3 * 2 ^ s) ∨
        (n = 4 ∧ (a, b) ∈ ({(2, 1), (3, 1)} : Finset (ℕ × ℕ))) ∨
        (n = 6 ∧ (a, b) ∈ ({(2, 1), (3, 1), (3, 2), (5, 1), (5, 4)} : Finset (ℕ × ℕ))) ∨
        (n = 10 ∧ (a, b) ∈ ({(2, 1), (3, 2)} : Finset (ℕ × ℕ))) ∨
        (n = 12 ∧ (a, b) = (2, 1)) ∨ (n = 18 ∧ (a, b) = (2, 1))) :
    ∀ p, ¬ IsLargeZsigmondyPrime a b n p := by
  rcases hexc with ⟨rfl, s, hs⟩ | ⟨rfl, hab⟩ | ⟨rfl, hab⟩ | ⟨rfl, hab⟩ | ⟨rfl, hab⟩ | ⟨rfl, hab⟩
  · exact not_large_two hcop hs
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine not_large_of_hc_eq (V := 5) hb hba hcop (by norm_num)
        (by push_cast; rw [hc_four]; norm_num) (by norm_num) ?_
      intro p hp hpr hL
      rw [show Nat.divisors 5 = {1, 5} by decide] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · norm_num at hpr
      · rcases hL.2 with h | h <;> norm_num at h
    · refine not_large_of_hc_eq (V := 10) hb hba hcop (by norm_num)
        (by push_cast; rw [hc_four]; norm_num) (by norm_num) ?_
      intro p hp hpr hL
      rw [show Nat.divisors 10 = {1, 2, 5, 10} by decide] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · norm_num at hpr
      · exact hL.1.not_dvd_of_lt (s := 1) (by norm_num) (by norm_num) (by norm_num)
      · rcases hL.2 with h | h <;> norm_num at h
      · norm_num at hpr
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine not_large_of_hc_eq (V := 3) hb hba hcop (by norm_num)
        (by push_cast; rw [hc_six (by norm_num) (by norm_num)]; norm_num) (by norm_num) ?_
      intro p hp hpr hL
      rw [show Nat.divisors 3 = {1, 3} by decide] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · norm_num at hpr
      · exact hL.1.not_dvd_of_lt (s := 2) (by norm_num) (by norm_num) (by norm_num)
    · refine not_large_of_hc_eq (V := 7) hb hba hcop (by norm_num)
        (by push_cast; rw [hc_six (by norm_num) (by norm_num)]; norm_num) (by norm_num) ?_
      intro p hp hpr hL
      rw [show Nat.divisors 7 = {1, 7} by decide] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · norm_num at hpr
      · rcases hL.2 with h | h <;> norm_num at h
    · refine not_large_of_hc_eq (V := 7) hb hba hcop (by norm_num)
        (by push_cast; rw [hc_six (by norm_num) (by norm_num)]; norm_num) (by norm_num) ?_
      intro p hp hpr hL
      rw [show Nat.divisors 7 = {1, 7} by decide] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · norm_num at hpr
      · rcases hL.2 with h | h <;> norm_num at h
    · refine not_large_of_hc_eq (V := 21) hb hba hcop (by norm_num)
        (by push_cast; rw [hc_six (by norm_num) (by norm_num)]; norm_num) (by norm_num) ?_
      intro p hp hpr hL
      rw [show Nat.divisors 21 = {1, 3, 7, 21} by decide] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · norm_num at hpr
      · exact hL.1.not_dvd_of_lt (s := 2) (by norm_num) (by norm_num) (by norm_num)
      · rcases hL.2 with h | h <;> norm_num at h
      · norm_num at hpr
    · refine not_large_of_hc_eq (V := 21) hb hba hcop (by norm_num)
        (by push_cast; rw [hc_six (by norm_num) (by norm_num)]; norm_num) (by norm_num) ?_
      intro p hp hpr hL
      rw [show Nat.divisors 21 = {1, 3, 7, 21} by decide] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · norm_num at hpr
      · exact hL.1.not_dvd_of_lt (s := 2) (by norm_num) (by norm_num) (by norm_num)
      · rcases hL.2 with h | h <;> norm_num at h
      · norm_num at hpr
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine not_large_of_hc_eq (V := 11) hb hba hcop (by norm_num)
        (by exact_mod_cast hc_ten_two_one) (by norm_num) ?_
      intro p hp hpr hL
      rw [show Nat.divisors 11 = {1, 11} by decide] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · norm_num at hpr
      · rcases hL.2 with h | h <;> norm_num at h
    · refine not_large_of_hc_eq (V := 55) hb hba hcop (by norm_num)
        (by exact_mod_cast hc_ten_three_two) (by norm_num) ?_
      intro p hp hpr hL
      rw [show Nat.divisors 55 = {1, 5, 11, 55} by decide] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · norm_num at hpr
      · exact hL.1.not_dvd_of_lt (s := 2) (by norm_num) (by norm_num) (by norm_num)
      · rcases hL.2 with h | h <;> norm_num at h
      · norm_num at hpr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hab
    refine not_large_of_hc_eq (V := 13) hb hba hcop (by norm_num)
      (by push_cast; rw [hc_twelve (by norm_num) (by norm_num)]; norm_num) (by norm_num) ?_
    intro p hp hpr hL
    rw [show Nat.divisors 13 = {1, 13} by decide] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · norm_num at hpr
    · rcases hL.2 with h | h <;> norm_num at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hab
    refine not_large_of_hc_eq (V := 57) hb hba hcop (by norm_num)
      (by push_cast; rw [hc_eighteen (by norm_num) (by norm_num)]; norm_num) (by norm_num) ?_
    intro p hp hpr hL
    rw [show Nat.divisors 57 = {1, 3, 19, 57} by decide] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num at hpr
    · exact hL.1.not_dvd_of_lt (s := 2) (by norm_num) (by norm_num) (by norm_num)
    · rcases hL.2 with h | h <;> norm_num at h
    · norm_num at hpr

end Helpers

/-- **Avcı's classification of large Zsigmondy primes.** Let $a > b$ be coprime positive
integers and let $n > 1$. There is a large Zsigmondy prime for $(a, b, n)$ if and only if none
of the following holds: $n = 2$ and $a + b = 2^s$ or $a + b = 3 \cdot 2^s$ for some natural
number $s$; $n = 4$ and $(a, b) \in \{(2, 1), (3, 1)\}$; $n = 6$ and
$(a, b) \in \{(2, 1), (3, 1), (3, 2), (5, 1), (5, 4)\}$; $n = 10$ and
$(a, b) \in \{(2, 1), (3, 2)\}$; $n = 12$ and $(a, b) = (2, 1)$; $n = 18$ and $(a, b) = (2, 1)$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Theorem 1
(the converse is the classification in the proof of Theorem 1). -/
public theorem exists_isLargeZsigmondyPrime_iff {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hcop : a.Coprime b) (hn : 1 < n) :
    (∃ p, IsLargeZsigmondyPrime a b n p) ↔
      ¬ ((n = 2 ∧ ∃ s : ℕ, a + b = 2 ^ s ∨ a + b = 3 * 2 ^ s) ∨
        (n = 4 ∧ (a, b) ∈ ({(2, 1), (3, 1)} : Finset (ℕ × ℕ))) ∨
        (n = 6 ∧ (a, b) ∈ ({(2, 1), (3, 1), (3, 2), (5, 1), (5, 4)} : Finset (ℕ × ℕ))) ∨
        (n = 10 ∧ (a, b) ∈ ({(2, 1), (3, 2)} : Finset (ℕ × ℕ))) ∨
        (n = 12 ∧ (a, b) = (2, 1)) ∨ (n = 18 ∧ (a, b) = (2, 1))) := by
  constructor
  · rintro ⟨p, hp⟩ hexc
    exact not_large_of_exc hb hba hcop hexc p hp
  · intro hexc
    by_contra hno
    apply hexc
    have H : ∀ p, ¬ IsLargeZsigmondyPrime a b n p := fun p hp => hno ⟨p, hp⟩
    rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
    · exact Or.inl ⟨rfl, exists_pow_of_not_large_two hb hcop H⟩
    · exact Or.inr (exc_of_not_large_of_three_le hb hba hcop hn3 H)

end

end MetaMathlibExt
